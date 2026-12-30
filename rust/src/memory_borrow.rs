//! Loans are separate from heap objects. A view can have many possible
//! roots, but never owns any of them. Conflict invalidation is lazy: a dead
//! loan is harmless until it is used, including via a copy or a defer.
use super::*;

#[derive(Clone)]
pub(super) struct Loan {
    pub roots: Rc<[usize]>,
    pub invalid: bool,
    pub exclusive: bool,
}

impl State {
    pub(super) fn roots<'a>(&'a self, v: &'a View) -> &'a [usize] {
        match v.loan {
            None => std::slice::from_ref(&v.id),
            Some(i) => &self.loans[i].roots,
        }
    }
    pub(super) fn loan(&mut self, mut roots: Vec<usize>, exclusive: bool) -> Option<View> {
        roots.sort_unstable();
        roots.dedup();
        let id = *roots.first()?;
        let index = self.loans.len();
        self.loans.push(Loan {
            roots: roots.into(),
            invalid: false,
            exclusive,
        });
        Some(View {
            id,
            whole: false,
            loan: Some(index),
        })
    }
    pub(super) fn borrow(&mut self, sources: &[View], mut exclusive: bool) -> Option<View> {
        if let [v] = sources {
            if v.loan.is_some() && !exclusive {
                return Some(*v);
            }
        }
        let mut roots = Vec::new();
        for v in sources {
            if let Some(i) = v.loan {
                if self.loans[i].invalid {
                    return None;
                }
                exclusive |= self.loans[i].exclusive;
            }
            roots.extend_from_slice(self.roots(v));
        }
        self.loan(roots, exclusive)
    }

    // A single owner represents a generation, independent of the names
    // through which the program accesses it. A subview keeps its lineage.
    pub(super) fn access(&mut self, v: View, exclusive: bool, consume: bool) -> Option<()> {
        self.access_span(v, exclusive, consume, None)
    }
    pub(super) fn access_span(
        &mut self,
        v: View,
        exclusive: bool,
        consume: bool,
        span: Option<(i128, i128)>,
    ) -> Option<()> {
        if !self.permits_worker_span(v, exclusive || consume, span) {
            return None;
        }
        let live = self.roots(&v).iter().all(|&id| {
            let obj = &self.objects[id];
            if v.loan.is_some() && obj.rows == Some(Rows::Drained) {
                return false;
            }
            rules::available(
                obj.effect.consume,
                obj.released_when.is_some(),
                obj.place.is_some_and(|p| p.kind == Destination::Slot),
                obj.place.is_some_and(|p| p.fill == Fill::Full),
            )
        });
        let invalid = v.loan.is_some_and(|i| self.loans[i].invalid);
        if !rules::admit(live, invalid, consume, v.whole) {
            return None;
        }
        if self.loans.is_empty() {
            return Some(());
        }
        let active = v.loan.map(|i| self.loans[i].roots.clone());
        let roots = active
            .as_deref()
            .unwrap_or_else(|| std::slice::from_ref(&v.id));
        let unique = exclusive || consume || v.loan.is_some_and(|i| self.loans[i].exclusive);
        for (i, loan) in self.loans.iter_mut().enumerate() {
            if loan.invalid || !unique && !loan.exclusive {
                continue;
            }
            let overlap = roots.iter().any(|id| loan.roots.binary_search(id).is_ok());
            loan.invalid |= rules::conflict(overlap, v.loan == Some(i), unique, loan.exclusive);
        }
        Some(())
    }
}

impl Proof<'_, '_, '_> {
    pub(super) fn dynamic_type(&self, t: Ref) -> bool {
        let s = &self.r.sources[t.file];
        s.node(t.node).kind == "DynamicArrayType"
            && s.node(t.node).op.is_empty()
            && s.role(t.node, "capacity").is_none()
            && s.role(t.node, "elem")
                .is_some_and(|node| values::number(self.r, Ref { node, ..t }))
    }
    // A stable local binding or field path. Looking it up must never
    // evaluate the argument twice (notably when choosing a loop rule).
    pub(super) fn binding(&self, x: Ref, st: &State) -> Option<Value> {
        let s = &self.r.sources[x.file];
        let mut arg = x.node;
        let mut fields = vec![];
        while s.node(arg).kind == "Selector" {
            if fields.len() >= values::NESTING_LIMIT {
                return None;
            }
            fields.push(s.text(s.role(arg, "field")?));
            arg = s.role(arg, "expr")?;
        }
        if s.node(arg).kind != "Ident" {
            return None;
        }
        let mut value = *st.names.get(&self.r.symbol(Ref { node: arg, ..x })?)?;
        for field in fields.into_iter().rev() {
            value = st.field(value, field)?;
        }
        Some(value)
    }
    pub(super) fn dynamic_target(&self, x: Ref, st: &State) -> Option<View> {
        let s = &self.r.sources[x.file];
        let first = *s.group(x.node, "args").first()?;
        let arg = s.role(first, "expr")?;
        if s.node(first).kind != "Unary" || s.node(first).op != "&" {
            return None;
        }
        let value = self.binding(Ref { node: arg, ..x }, st)?;
        let Value::Buffer(v) = value else { return None };
        (v.whole && st.objects[v.id].dynamic).then_some(v)
    }
    pub(super) fn relocate(
        &mut self,
        x: Ref,
        callee: Ref,
        v: View,
        st: &mut State,
        d: usize,
    ) -> Option<Value> {
        let s = &self.r.sources[x.file];
        if !self.standalone(x) {
            return None;
        }
        match s.group(x.node, "args") {
            [_] if self.r.native_builtin(callee, "clear") => (),
            [_, size] if !self.r.native_builtin(callee, "clear") => {
                if !(0..=1_000_000).contains(
                    &self
                        .shapes
                        .untyped_integer(Ref { node: *size, ..x }, d + 1)?,
                ) {
                    return None;
                }
            }
            _ => return None,
        }
        // A smaller length can also invalidate a logical range. Do
        // not rely on whether this particular allocation moved.
        st.access(v, true, false)?;
        self.cover_allocation(x);
        Some(Value::Unit)
    }
    pub(super) fn grow(&mut self, x: Ref, v: View, st: &mut State, d: usize) -> Option<Value> {
        let s = &self.r.sources[x.file];
        let args = s.group(x.node, "args");
        if args.len() < 2 || !self.standalone(x) {
            return None;
        }
        for &node in &args[1..] {
            self.plain(Ref { node, ..x }, st, d + 1)?;
        }
        // A successful growth can relocate even if the source text does not
        // mention capacity. Assume all earlier views lost their generation.
        st.access(v, true, false)?;
        self.cover_allocation(x);
        Some(Value::Unit)
    }
}

// A direct Boolean selector can narrow the result when the actual argument
// is known. The ordinary body check still proves both exits. No inference
// from a parameter's name, argument order or an arbitrary Boolean expression.
#[derive(Clone, Copy)]
pub(super) struct Selection {
    pub flag: usize,
    pub on: [usize; 2],
}

impl Proof<'_, '_, '_> {
    pub(super) fn selection(&mut self, body: Ref, params: &[(Ref, Kind, Effect)]) -> Option<Selection> {
        let s = &self.r.sources[body.file];
        let at = |node| Ref { node, ..body };
        let slot = |id| {
            if s.node(id).kind != "Ident" {
                return None;
            }
            let key = self.r.symbol(at(id))?;
            params
                .iter()
                .position(|(n, _, _)| self.r.symbol(*n) == Some(key))
        };
        // Compose a proven selector through a direct, effect-free argument
        // permutation. Reuse only a completed summary of the resolved callee.
        // Named arguments, computed values and control flow need their own
        // proof; retaining every possible source remains sound there.
        if let [stmt] = s.node(body.node).children.as_ref() {
            if s.node(*stmt).kind != "Return" { return None; }
            let [call] = s.group(*stmt, "values") else { return None; };
            if s.node(*call).kind != "Call" { return None; }
            let decl = self.shapes.procedure(at(s.role(*call, "callee")?), 1)?;
            let callee = self.procedures.get(&decl)?;
            let summary = self.summaries.get(callee)?.as_ref()?;
            let test = summary.selection?;
            let args = s.group(*call, "args");
            if !summary.paths.is_empty() || args.len() != summary.params.len()
                || args.iter().any(|&id| s.node(id).kind != "Ident") {
                return None;
            }
            let mapped = |i: usize| slot(*args.get(i)?);
            return Some(Selection {
                flag: mapped(test.flag)?,
                on: [mapped(test.on[0])?, mapped(test.on[1])?],
            });
        }
        let returned = |stmt| {
            if s.node(stmt).kind != "Return" {
                return None;
            }
            let [v] = s.group(stmt, "values") else {
                return None;
            };
            slot(*v)
        };
        let [branch, tail] = s.node(body.node).children.as_ref() else {
            return None;
        };
        if s.node(*branch).kind != "If"
            || s.role(*branch, "else").is_some()
            || s.role(*branch, "init").is_some()
        {
            return None;
        }
        let cond = s.role(*branch, "cond")?;
        let [leaf] = s.node(s.role(*branch, "body")?).children.as_ref() else {
            return None;
        };
        let mut on = [returned(*tail)?, returned(*leaf)?];
        let flag = if s.node(cond).kind == "Unary" && s.node(cond).op == "!" {
            on.swap(0, 1);
            slot(s.role(cond, "expr")?)?
        } else {
            slot(cond)?
        };
        Some(Selection { flag, on })
    }
}
