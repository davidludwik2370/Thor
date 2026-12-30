//! Result provenance for slice projections that preserve all backing storage. Summaries
//! contain formal parameter indices only. Actual owners stay in the caller.
use super::*;
use std::rc::Rc;

#[derive(Clone)]
enum Value {
    Scalar,
    ScalarBorrow,
    Slice(Vec<usize>),
    Fixed(usize),
}
type Env = HashMap<usize, Value>;

#[derive(Clone, Copy)]
enum Parameter {
    Scalar,
    Slice,
    ScalarBorrow,
}

#[derive(Clone, Copy)]
struct Slots {
    count: usize,
    // None denotes a single scalar result, e.g. a computed index.
    slice: Option<usize>,
    // Only a single, ordinary slice result may receive a borrowed header.
    named: Option<usize>,
}

struct Summary {
    slots: Slots,
    params: Vec<(NodeId, Parameter)>,
    origins: Vec<usize>,
}

struct Loan {
    origins: Vec<usize>,
    name: Ref,
    writable: bool,
    last_use: Option<usize>,
}

#[derive(Default)]
pub(super) struct Views {
    summaries: HashMap<Ref, Option<Rc<Summary>>>,
    loans: Vec<Loan>,
}

// Above this cap decline the summary. Never discard a possible backing owner.
const MAX_ORIGINS: usize = u64::BITS as usize;
fn merge(to: &mut Vec<usize>, from: &[usize]) -> Option<()> {
    for &id in from {
        if !to.contains(&id) {
            if to.len() == MAX_ORIGINS {
                return None;
            }
            to.push(id);
        }
    }
    Some(())
}

impl Check<'_, '_> {
    // Cheap dispatch: most declarations and most procedure results are not slices.
    pub(super) fn single_result(&self, p: Ref) -> Option<Ref> {
        let (ty, named) = self.single_projection_result(p)?;
        named.is_none().then_some(ty)
    }

    pub(super) fn single_projection_result(&self, p: Ref) -> Option<(Ref, Option<usize>)> {
        let s = &self.r.sources[p.file];
        let sig = s.role(p.node, "type")?;
        let [f] = s.node(s.role(sig, "results")?).children.as_ref() else {
            return None;
        };
        if s.role(*f, "default").is_some()
            || !s.group(*f, "attributes").is_empty()
        {
            return None;
        }
        let t = s.role(*f, "type")?;
        let named = match s.group(*f, "names") {
            [] => None,
            [n] if s.text(*n) == "_" => None,
            [n] if s.node(*n).kind == "Ident" => Some(self.r.symbol(Ref { node: *n, ..p })?),
            _ => return None,
        };
        Some((Ref { node: t, ..p }, named))
    }

    // Preserve the exact slice slot. Other slots must be plain scalar
    // expressions on every returning branch, including the status removed
    // by or_panic. Never treat the entire tuple as one header.
    fn projection_result(&mut self, p: Ref, depth: usize) -> Option<Slots> {
        let s = &self.r.sources[p.file];
        let sig = s.role(p.node, "type")?;
        let fields = &s.node(s.role(sig, "results")?).children;
        if fields.len() == 1 {
            let (ty, named) = self.single_projection_result(p)?;
            let slice = if values::number(self.r, ty) {
                if named.is_some() {
                    return None;
                }
                None
            } else {
                let result = self.shapes.slice_type(ty, depth)?;
                if !self.flat_slice_type(result, depth + 1) {
                    return None;
                }
                Some(0)
            };
            return Some(Slots { count: 1, slice, named });
        }
        if !(2..=MAX_ORIGINS).contains(&fields.len()) {
            return None;
        }
        let mut found = None;
        for (i, &field) in fields.iter().enumerate() {
            if !self.step(Ref { node: field, ..p }, depth + 1)
                || s.role(field, "default").is_some()
                || !s.group(field, "attributes").is_empty()
                || !s
                    .group(field, "names")
                    .iter()
                    .all(|&n| s.names.get(s.node(n).name) == "_")
            {
                return None;
            }
            let ty = Ref {
                node: s.role(field, "type")?,
                ..p
            };
            if i + 1 == fields.len() && !self.r.native_builtin(ty, "bool") {
                return None;
            }
            if !values::number(self.r, ty) {
                if found.is_some() {
                    return None;
                }
                let result = self.shapes.slice_type(ty, depth + 1)?;
                if !self.flat_slice_type(result, depth + 1) {
                    return None;
                }
                found = Some(Slots {
                    count: fields.len(),
                    slice: Some(i),
                    named: None,
                });
            }
        }
        found
    }

    fn projection(&mut self, p: Ref, depth: usize) -> Option<Rc<Summary>> {
        if let Some(summary) = self.views.summaries.get(&p) {
            return summary.clone();
        }
        let slots = self.projection_result(p, depth)?;
        // A recursive edge cannot manufacture a postcondition.
        self.views.summaries.insert(p, None);
        let s = &self.r.sources[p.file];
        let r = |node| Ref { node, ..p };
        if !self.step(p, depth)
            || s.node(p.node).data["pure"] == true
            || has_directive(s.text(p.node), &[])
        {
            return None;
        }
        let sig = s.role(p.node, "type")?;
        let mut env = Env::new();
        let mut params = Vec::new();
        for &f in s.node(s.role(sig, "params")?).children.iter() {
            let ty = r(s.role(f, "type")?);
            if s.node(f).kind != "Field"
                || s.role(f, "default").is_some()
                || !s.group(f, "attributes").is_empty()
                || s.node(f).data["variadic"] == true
                || s.node(f).data["using_field"] == true
            {
                return None;
            }
            let slice = self
                .shapes
                .slice_type(ty, depth + 1)
                .is_some_and(|t| self.flat_slice_type(t, depth + 1));
            let kind = if slice {
                Parameter::Slice
            } else if values::number(self.r, ty) {
                Parameter::Scalar
            } else if s.node(ty.node).kind == "PointerType"
                && s.role(ty.node, "elem")
                    .is_some_and(|n| values::number(self.r, r(n)))
            {
                Parameter::ScalarBorrow
            } else {
                return None;
            };
            for &n in s.group(f, "names") {
                if !self.step(r(n), depth + 1)
                    || params.len() >= MAX_ORIGINS
                    || s.node(n).kind != "Ident"
                {
                    return None;
                }
                env.insert(
                    self.r.symbol(r(n))?,
                    match kind {
                        Parameter::Slice => Value::Slice(vec![params.len()]),
                        Parameter::Scalar => Value::Scalar,
                        Parameter::ScalarBorrow => Value::ScalarBorrow,
                    },
                );
                params.push((n, kind));
            }
        }
        let mut origins = Vec::new();
        if !self.projection_stmt(
            r(s.role(p.node, "body")?),
            &mut env,
            &mut origins,
            slots,
            depth + 1,
        )? || (slots.slice.is_some() && origins.is_empty())
        {
            return None;
        }
        let summary = Rc::new(Summary {
            params,
            origins,
            slots,
        });
        self.views.summaries.insert(p, Some(summary.clone()));
        Some(summary)
    }

    fn projection_stmt(
        &mut self,
        at: Ref,
        env: &mut Env,
        origins: &mut Vec<usize>,
        slots: Slots,
        depth: usize,
    ) -> Option<bool> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let result = match s.node(at.node).kind.as_str() {
            "Other" if comment_group(s, at.node) => false,
            "Block" => {
                let mut returns = false;
                for &n in s.node(at.node).children.iter() {
                    if returns {
                        break;
                    }
                    returns = self.projection_stmt(r(n), env, origins, slots, depth + 1)?;
                }
                returns
            }
            "Return" => {
                let values = s.group(at.node, "values");
                if values.is_empty() && slots.named.is_some() {
                    // Each assignment below contributes all its possible
                    // origins. The initial nil result adds no borrow.
                    self.coverage.checked(at);
                    return Some(true);
                }
                if values.len() != slots.count {
                    return None;
                }
                for (i, &node) in values.iter().enumerate() {
                    match self.projection_expr(r(node), Some(env), depth + 1)? {
                        Value::Slice(v) if Some(i) == slots.slice => merge(origins, &v)?,
                        Value::Scalar if Some(i) != slots.slice => {}
                        _ => return None,
                    }
                }
                true
            }
            // A write through a borrowed number cannot retain, replace or
            // release slice storage. Require an actual local at every call.
            "Assignment" if matches!(s.node(at.node).op.as_str(), "=" | "+=" | "-=" | "*=") => {
                let ([dst], [src]) = (s.group(at.node, "lhs"), s.group(at.node, "rhs")) else {
                    return None;
                };
                if s.node(*dst).kind == "Ident"
                    && s.node(at.node).op == "="
                    && slots.named.is_some_and(|id| self.r.symbol(r(*dst)) == Some(id))
                {
                    let Value::Slice(v) = self.projection_expr(r(*src), Some(env), depth + 1)? else {
                        return None;
                    };
                    // Union even superseded writes. Never let one arm's last
                    // assignment erase the other arm's owner, or add the
                    // mutable output to the environment of stable inputs.
                    merge(origins, &v)?;
                    self.coverage.checked(at);
                    return Some(false);
                }
                if s.node(*dst).kind != "Deref"
                    || !matches!(
                        self.projection_expr(r(s.role(*dst, "expr")?), Some(env), depth + 1)?,
                        Value::ScalarBorrow
                    )
                    || !matches!(
                        self.projection_expr(r(*src), Some(env), depth + 1)?,
                        Value::Scalar
                    )
                {
                    return None;
                }
                false
            }
            "Declaration" => {
                let [n] = s.group(at.node, "names") else {
                    return None;
                };
                let [v] = s.group(at.node, "values") else {
                    return None;
                };
                if s.node(*n).kind != "Ident"
                    || s.role(at.node, "type").is_some()
                    || !plain_local_attributes(s, at.node)
                    || !crate::scoped::names(s, at.node).is_empty()
                {
                    return None;
                }
                let value = self.projection_expr(r(*v), Some(env), depth + 1)?;
                env.insert(self.r.symbol(r(*n))?, value);
                false
            }
            "If" => {
                if s.role(at.node, "init").is_some()
                    || !matches!(
                        self.projection_expr(r(s.role(at.node, "cond")?), Some(env), depth + 1)?,
                        Value::Scalar
                    )
                {
                    return None;
                }
                let yes = self.projection_stmt(
                    r(s.role(at.node, "body")?),
                    env,
                    origins,
                    slots,
                    depth + 1,
                )?;
                // Bindings are keyed by declaration identity; arm-local names cannot
                // be referenced in another arm. Result writes only add origins.
                let no = if let Some(n) = s.role(at.node, "else") {
                    self.projection_stmt(r(n), env, origins, slots, depth + 1)?
                } else {
                    false
                };
                yes && no
            }
            _ => return None,
        };
        self.coverage.checked(at);
        Some(result)
    }

    fn projection_expr(&mut self, at: Ref, env: Option<&Env>, depth: usize) -> Option<Value> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let v = match s.node(at.node).kind.as_str() {
            "Ident" => {
                if self.r.native_builtin(at, "true") || self.r.native_builtin(at, "false") {
                    Value::Scalar
                } else {
                    let id = self.r.symbol(at)?;
                    if let Some(local) = env.and_then(|e| e.get(&id)) {
                        local.clone()
                    } else if env.is_none() {
                        match &self.locals.get(s.text(at.node)).copied() {
                            Some(Local::Array | Local::Buffer) => Value::Fixed(id),
                            Some(Local::Borrow) => Value::ScalarBorrow,
                            Some(
                                Local::ArrayOwner
                                | Local::SliceOwner
                                | Local::Table
                                | Local::WritableTable,
                            ) => Value::Slice(vec![id]),
                            Some(Local::ReturnedView(i)) => {
                                Value::Slice(self.views.loans[*i].origins.clone())
                            }
                            Some(Local::Scalar) if self.fixed_storage(at, depth+1).is_some() => Value::Fixed(id),
                            Some(Local::Scalar | Local::LiteralBool(..)) => Value::Scalar,
                            _ if self.shapes.untyped_integer(at, depth + 1).is_some() => {
                                Value::Scalar
                            }
                            _ => return None,
                        }
                    } else if self.shapes.untyped_integer(at, depth + 1).is_some() {
                        Value::Scalar
                    } else {
                        return None;
                    }
                }
            }
            "Deref" if env.is_some() => {
                if !matches!(
                    self.projection_expr(r(s.role(at.node, "expr")?), env, depth + 1)?,
                    Value::ScalarBorrow
                ) {
                    return None;
                }
                Value::Scalar
            }
            "Literal" if s.node(at.node).op == "integer" => Value::Scalar,
            "Paren" => self.projection_expr(r(s.role(at.node, "expr")?), env, depth + 1)?,
            // At the outer call, start a numeric borrow only from live storage.
            // Inside a cached helper, only an existing formal borrow can flow
            // to another helper. No pointer can be stored or returned.
            "Unary" if env.is_none() && s.node(at.node).op == "&" => {
                let target = r(s.role(at.node, "expr")?);
                if !self.local(target, Local::Scalar) || self.literal_parameter(target).is_some() {
                    return None;
                }
                Value::ScalarBorrow
            }
            "Unary" if matches!(s.node(at.node).op.as_str(), "!" | "+" | "-") => {
                match self.projection_expr(r(s.role(at.node, "expr")?), env, depth + 1)? {
                    Value::Scalar => Value::Scalar,
                    _ => return None,
                }
            }
            "Binary"
                if matches!(
                    s.node(at.node).op.as_str(),
                    "+" | "-"
                        | "*"
                        | "/"
                        | "%"
                        | "=="
                        | "!="
                        | "<"
                        | "<="
                        | ">"
                        | ">="
                        | "&&"
                        | "||"
                ) =>
            {
                for k in ["left", "right"] {
                    if !matches!(
                        self.projection_expr(r(s.role(at.node, k)?), env, depth + 1)?,
                        Value::Scalar
                    ) {
                        return None;
                    }
                }
                Value::Scalar
            }
            "Slice" => {
                let base = self.projection_expr(r(s.role(at.node, "expr")?), env, depth + 1)?;
                for k in ["low", "high"] {
                    if let Some(n) = s.role(at.node, k) {
                        if !matches!(self.projection_expr(r(n), env, depth + 1)?, Value::Scalar) {
                            return None;
                        }
                    }
                }
                match base {
                    Value::Fixed(id) => Value::Slice(vec![id]),
                    v @ Value::Slice(_) => v,
                    _ => return None,
                }
            }
            "Ternary" => {
                if !matches!(
                    self.projection_expr(r(s.role(at.node, "cond")?), env, depth + 1)?,
                    Value::Scalar
                ) {
                    return None;
                }
                match (
                    self.projection_expr(r(s.role(at.node, "x")?), env, depth + 1)?,
                    self.projection_expr(r(s.role(at.node, "y")?), env, depth + 1)?,
                ) {
                    (Value::Slice(mut a), Value::Slice(b)) => {
                        merge(&mut a, &b)?;
                        Value::Slice(a)
                    }
                    (Value::Scalar, Value::Scalar) => Value::Scalar,
                    _ => return None,
                }
            }
            "Call" => {
                let callee = r(s.role(at.node, "callee")?);
                let args = s.group(at.node, "args");
                if self.r.native_builtin(callee, "len") {
                    let [arg] = args else { return None };
                    if !matches!(
                        self.projection_expr(r(*arg), env, depth + 1)?,
                        Value::Slice(_) | Value::Fixed(_)
                    ) {
                        return None;
                    }
                    Value::Scalar
                } else {
                    let (slots, result) = self.projected_call(at, env, depth)?;
                    if slots.count != 1 {
                        return None;
                    }
                    if slots.slice.is_some() {
                        Value::Slice(result)
                    } else {
                        Value::Scalar
                    }
                }
            }
            _ => return None,
        };
        self.coverage.checked(at);
        Some(v)
    }

    fn projected_call(
        &mut self,
        at: Ref,
        env: Option<&Env>,
        depth: usize,
    ) -> Option<(Slots, Vec<usize>)> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let callee = r(s.role(at.node, "callee")?);
        let args = s.group(at.node, "args");
        // Only compile-time resolved targets. No trusted result based on spelling.
        let decl = self.shapes.procedure(callee, depth + 1)?;
        let proc = if let Some(&proc) = self.procedures.get(&decl) {
            proc
        } else {
            // The package table excludes block-local procedure constants.
            // Resolve the actual declaration, never a caller-specific callback
            // binding: this summary can be reused from another caller.
            let src = &self.r.sources[decl.file];
            let [value] = src.group(decl.node, "values") else {
                return None;
            };
            if !src
                .node(decl.node)
                .parent
                .is_some_and(|n| src.node(n).kind == "Block")
                || !plain_local_attributes(src, decl.node)
                || src.node(*value).kind != "Procedure"
            {
                return None;
            }
            Ref {
                node: *value,
                ..decl
            }
        };
        let sum = self.projection(proc, depth + 1)?;
        if args.len() != sum.params.len() {
            return None;
        }
        let mut result = Vec::new();
        let mut supplied = 0u64;
        for (index, &arg) in args.iter().enumerate() {
            let (i, x) = if s.node(arg).kind == "FieldValue" {
                let name = s.text(s.role(arg, "field")?);
                let i = sum
                    .params
                    .iter()
                    .position(|(n, _)| self.r.sources[proc.file].text(*n) == name)?;
                (i, r(s.role(arg, "value")?))
            } else {
                (index, r(arg))
            };
            let bit = 1u64 << i;
            if supplied & bit != 0 {
                return None;
            }
            supplied |= bit;
            let actual = self.projection_expr(x, env, depth + 1)?;
            match (actual, sum.params[i].1) {
                (Value::Scalar, Parameter::Scalar)
                | (Value::ScalarBorrow, Parameter::ScalarBorrow) => {}
                (Value::Slice(ids), Parameter::Slice) => {
                    if sum.origins.contains(&i) {
                        merge(&mut result, &ids)?;
                    }
                }
                _ => return None,
            }
        }
        Some((sum.slots, result))
    }

    pub(super) fn optional_view(
        &mut self,
        mut at: Ref,
        names: &[NodeId],
        mut depth: usize,
    ) -> Option<bool> {
        let s = &self.r.sources[at.file];
        while s.node(at.node).kind == "Paren" {
            depth += 1;
            if !self.step(at, depth) {
                return Some(false);
            }
            at.node = s.role(at.node, "expr")?;
        }
        if s.node(at.node).kind != "OrPanic" {
            return None;
        }
        let call = Ref {
            node: s.role(at.node, "expr")?,
            ..at
        };
        if s.node(call.node).kind != "Call" {
            return None;
        }
        let (slots, origins) = self.projected_call(call, None, depth + 1)?;
        let slice = slots.slice?;
        if slots.count != names.len() + 1 || slice >= names.len() {
            return Some(false);
        }
        self.coverage.checked(call);
        for (i, &node) in names.iter().enumerate() {
            if s.node(node).kind != "Ident" {
                return Some(false);
            }
            if s.text(node) == "_" || i == slice {
                continue;
            }
            if !self.bind(s.text(node), Local::Scalar) {
                return Some(false);
            }
        }
        let name = Ref {
            node: names[slice],
            ..at
        };
        if s.text(name.node) == "_" {
            return Some(true);
        }
        if self.declaration_block(name).is_none() {
            return Some(false);
        }
        let kind = self.register_view(name, origins);
        Some(self.bind(s.text(name.node), kind))
    }

    fn projection_call(&mut self, at: Ref, depth: usize) -> bool {
        self.called_body(at, depth)
            .and_then(|p| self.single_projection_result(p))
            .is_some_and(|(ty, _)| self.shapes.slice_type(ty, depth).is_some())
    }

    // A temporary projection has no uses beyond the consuming expression. Its
    // index is evaluated after the slice header. It may update a live number,
    // but must preserve all backing storage until the read.
    pub(super) fn temporary_view_read(
        &mut self,
        base: Ref,
        index: Option<Ref>,
        depth: usize,
    ) -> bool {
        self.projection_call(base, depth)
            && matches!(
                self.projection_expr(base, None, depth + 1),
                Some(Value::Slice(_))
            )
            && index.is_none_or(|i| {
                if matches!(self.projection_expr(i, None, depth + 1), Some(Value::Scalar)) {
                    return true;
                }
                self.note(i, "Vet cannot prove that evaluating this index leaves the returned slice’s backing storage live until the read.");
                false
            })
    }
    pub(super) fn returned_view(&mut self, at: Ref, name: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        match s.node(at.node).kind.as_str() {
            "Call" if self.projection_call(at, depth) => {}
            // Use the same origin calculation for direct, parenthesized
            // and helper-produced views. A dynamic header alone is a copy,
            // not a borrow. Only an actual slice can borrow that storage.
            "Ident" | "Slice" | "Paren" => {
                let mut n = at.node;
                let mut sliced = false;
                let mut d = depth;
                while matches!(s.node(n).kind.as_str(), "Slice" | "Paren") {
                    d += 1;
                    if !self.step(Ref { node: n, ..at }, d) { return None; }
                    sliced |= s.node(n).kind == "Slice";
                    n = s.role(n, "expr")?;
                }
                if s.node(n).kind == "Ident" {
                    match self.locals.get(s.text(n)).copied()? {
                        Local::Table | Local::SliceOwner | Local::ReturnedView(_) => {}
                        Local::Array | Local::Buffer | Local::ArrayOwner if sliced => {}
                        Local::Scalar if sliced && self.fixed_storage(Ref{node:n,..at},d+1).is_some() => {}
                        _ => return None,
                    }
                } else if s.node(n).kind != "Call" || !self.projection_call(Ref { node: n, ..at }, d) {
                    return None;
                }
            }
            _ => return None,
        }
        if self.declaration_block(name).is_none() {
            return None;
        }
        let Value::Slice(origins) = self.projection_expr(at, None, depth + 1)? else {
            return None;
        };
        Some(self.register_view(name, origins))
    }

    fn register_view(&mut self, name: Ref, origins: Vec<usize>) -> Local {
        let writable = origins.iter().all(|id| {
            let sym = &self.r.symbols[*id];
            matches!(
                self.locals.get(sym.name.as_str()),
                Some(Local::Array | Local::Buffer | Local::SliceOwner | Local::ArrayOwner)
            ) && !sym.constant
                && !sym.immutable
                && !sym.parameter
        });
        let i = self.views.loans.len();
        self.views.loans.push(Loan {
            origins,
            name,
            writable,
            last_use: None,
        });
        Local::ReturnedView(i)
    }
    pub(super) fn view(&self, at: Ref, write: bool) -> bool {
        if self.views.loans.is_empty() {
            return false;
        }
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Ident"
            && matches!(self.locals.get(s.text(at.node)),Some(Local::ReturnedView(i))
                if (!write||self.views.loans[*i].writable) && self.r.symbol(at)==self.r.symbol(self.views.loans[*i].name))
    }

    // Evaluate liveness only at an operation which can invalidate backing. A
    // use inside a loop outside the binding's block can run again on a back edge.
    pub(super) fn permits_view_invalidation(
        &mut self,
        owner: Ref,
        operation: Ref,
        depth: usize,
    ) -> bool {
        if self.views.loans.is_empty() {
            return true;
        }
        let Some(root) = self.r.symbol(owner) else {
            return false;
        };
        let s = &self.r.sources[operation.file];
        let mut matching = Vec::new();
        for kind in self.locals.values() {
            if let Local::ReturnedView(i) = kind {
                if self.views.loans[*i].origins.contains(&root) {
                    matching.push(*i)
                }
            }
        }
        for i in matching {
            let name = self.views.loans[i].name;
            let end = if let Some(end) = self.views.loans[i].last_use {
                end
            } else {
                let Some(block) = self.declaration_block(name) else {
                    return false;
                };
                let Some(symbol) = self.r.symbol(name) else {
                    return false;
                };
                if block.file != operation.file {
                    return false;
                }
                let mut end = s.node(name.node).span.end;
                for n in s.descendants(block.node) {
                    let site = Ref { node: n, ..owner };
                    if !self.step(site, depth + 1) {
                        return false;
                    }
                    if s.node(n).kind != "Ident"
                        || s.text(n) != s.text(name.node)
                        || self.r.symbol(site) != Some(symbol)
                    {
                        continue;
                    }
                    end = end.max(s.node(n).span.end);
                    for parent in s.ancestors(n).take_while(|p| *p != block.node) {
                        if !self.step(
                            Ref {
                                node: parent,
                                ..site
                            },
                            depth + 1,
                        ) {
                            return false;
                        }
                        if s.node(parent).kind == "Defer" {
                            end = s.node(block.node).span.end;
                        } else if matches!(s.node(parent).kind.as_str(), "For" | "Range") {
                            end = end.max(s.node(parent).span.end)
                        }
                    }
                }
                self.views.loans[i].last_use = Some(end);
                end
            };
            if end > s.node(operation.node).span.start {
                self.note(operation,format!("This operation may invalidate backing storage while the returned slice '{}' can still be used. Finish using the view first, or recreate it after the change and check its bounds again.",s.text(name.node)));
                return false;
            }
        }
        true
    }
}
