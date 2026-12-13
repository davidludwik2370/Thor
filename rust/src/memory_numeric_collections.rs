//! Stack literals initialize independent logical numbers. A subsequent whole
//! array or row copy is shallow, so these kinds are deliberately never handed
//! out as generic arrays, free-standing views or writable borrows.
use super::*;

pub(super) struct Collection {
    declaration: Ref,
    // Advance after each unconditional registration instead of rescanning
    // all prior slots for every field in a large table.
    through: Ref,
    pub(super) row: bool,
    pub(super) frozen: bool,
    // Remaining element or field releases. An empty set means all slots
    // have a deferred cleanup, not that any of them is dead yet.
    pending: HashMap<(usize, Option<String>), Ref>,
}

impl Check<'_, '_> {
    pub(super) fn numeric_collection(&self, at: Ref) -> Option<usize> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Ident" {
            return None;
        }
        let &Local::NumericCollection(i) = self.locals.get(s.text(at.node))? else {
            return None;
        };
        (self.r.symbols[self.r.symbol(at)?].reference == self.numeric_collections[i].declaration)
            .then_some(i)
    }

    fn numeric_view(&self, at: Ref) -> Option<usize> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Slice"
            || s.role(at.node, "low").is_some()
            || s.role(at.node, "high").is_some()
        {
            return None;
        }
        self.numeric_collection(Ref {
            node: s.role(at.node, "expr")?,
            ..at
        })
    }

    pub(super) fn numeric_membership(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let (Some(a), Some(b)) = (s.role(at.node, "left"), s.role(at.node, "right")) else {
            return false;
        };
        let child = |node| Ref { node, ..at };
        if let Some(i) = self
            .numeric_collection(child(b))
            .or_else(|| self.numeric_view(child(b)))
        {
            return !self.numeric_collections[i].row && self.big_operand(child(a), depth + 1);
        }
        s.node(b).kind == "Compound"
            && s.role(b, "type").is_none()
            && s.text(b).starts_with('[')
            && self.big_operand(child(a), depth + 1)
            && s.group(b, "elems")
                .iter()
                .all(|&n| self.big_operand(child(n), depth + 1))
    }

    // A flat row accepts only positional, independently copied fields. In
    // particular a string here must not borrow from another local allocation.
    fn numeric_row_type(&mut self, ty: Ref, depth: usize) -> Option<()> {
        let s = &self.r.sources[ty.file];
        if s.role(ty.node, "params").is_some() || s.text(ty.node).contains('#') {
            return None;
        }
        let mut numbers = 0;
        for &f in s.node(s.role(ty.node, "fields")?).children.iter() {
            if !self.step(Ref { node: f, ..ty }, depth + 1)
                || s.group(f, "names").len() != 1
                || s.role(f, "default").is_some()
                || !s.group(f, "attributes").is_empty()
            {
                return None;
            }
            let t = Ref {
                node: s.role(f, "type")?,
                ..ty
            };
            if self.r.logical_type(t).is_some() {
                numbers += 1
            } else if !self.r.native_builtin(t, "string") && !values::number(self.r, t) {
                return None;
            }
        }
        (numbers > 0).then_some(())
    }

    pub(super) fn numeric_collection_binding(
        &mut self,
        at: Ref,
        names: &[NodeId],
        v: Ref,
        depth: usize,
    ) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        let n = s.node(v.node);
        if !s.node(at.node).mutable && !s.node(at.node).immutable {
            if let [name] = names {
                if n.kind == "StructType"
                    && self.numeric_row_type(v, depth).is_some()
                    && s.node(s.role(v.node, "fields")?).children.len() > 1
                {
                    return Some(self.bind(s.text(*name), Local::NumericRowType(v)));
                }
            }
            return None;
        }
        if n.kind == "Call" {
            let [arg] = s.group(v.node, "args") else {
                return None;
            };
            if s.node(*arg).kind == "Unary" && s.node(*arg).op == "**"
                || self.local(child(*arg), Local::EmptyNumbers)
            {
                let plan = crate::extremaplan::plan(self.r, v)?;
                match (names, plan.parts.as_slice()) {
                    ([_], [(crate::extremaplan::Part::Array, id)])
                        if !plan.optional
                            && self
                                .numeric_collection(child(*id))
                                .is_some_and(|i| !self.numeric_collections[i].row) =>
                    {
                        ()
                    }
                    ([_, ok], [(crate::extremaplan::Part::Slice, _)])
                        if plan.optional && self.local(child(*arg), Local::EmptyNumbers) =>
                    {
                        if s.text(*ok) != "_" && !self.bind(s.text(*ok), Local::Scalar) {
                            return Some(false);
                        }
                    }
                    _ => return None,
                }
                self.collection_results.push((at, v));
                self.coverage.checked(v);
                return Some(self.bind(s.text(names[0]), Local::Big));
            }
            let i = self.numeric_view(child(*arg))?;
            let row = self.numeric_collections[i].row;
            let callee = child(s.role(v.node, "callee")?);
            let kind = match names {
                [_, status]
                    if !row
                        && crate::extremaplan::plan(self.r, v).is_some_and(|p| {
                            p.optional
                                && matches!(
                                    p.parts.as_slice(),
                                    [(crate::extremaplan::Part::Slice, _)]
                                )
                        }) =>
                {
                    if s.text(*status) != "_" && !self.bind(s.text(*status), Local::Scalar) {
                        return Some(false);
                    }
                    Local::Big
                }
                [_] if !n.spans.contains_key("ellipsis") => match (
                    crate::evaluation::library_member(self.r, callee, "thor:basic").as_deref(),
                    row,
                ) {
                    (Some("sum"), false) => Local::Big,
                    (Some("sorted"), false) => {
                        // basic.sorted allocates a new slice but copies the
                        // element headers. Pin the originals against writes.
                        self.numeric_collections[i].frozen = true;
                        Local::SortedNumbers
                    }
                    (Some("table"), true) => Local::OwnedText,
                    _ => return None,
                },
                _ => return None,
            };
            if kind == Local::Big {
                self.collection_results.push((at, v));
            }
            self.coverage.checked(v);
            return Some(self.bind(s.text(names[0]), kind));
        }
        let [name] = names else { return None };
        if n.kind != "Compound"
            || s.role(v.node, "type").is_some()
            || !s.text(v.node).starts_with('[')
        {
            return None;
        }
        let elems = s.group(v.node, "elems");
        let first = *elems.first()?;
        let row = if s.node(first).kind == "Compound" {
            let ty = s.role(first, "type")?;
            let spec = match self.locals.get(s.text(ty)) {
                Some(Local::NumericRowType(spec)) => *spec,
                // A single-field type can already be bound by the ordinary
                // numeric record proof. File-level records have no local.
                None | Some(Local::BigFieldType(_)) => {
                    let spec = values::constant(self.r, child(ty))?;
                    if spec.file != at.file || s.node(spec.node).kind != "StructType" {
                        return None;
                    }
                    self.numeric_row_type(spec, depth + 1)?;
                    spec
                }
                _ => return None,
            };
            Some((ty, s.node(s.role(spec.node, "fields")?).children.as_ref()))
        } else {
            None
        };
        let mut pending = HashMap::new();
        for (i, &elem) in elems.iter().enumerate() {
            if !self.step(child(elem), depth + 1) {
                return Some(false);
            }
            if let Some((ty, fields)) = row {
                let args = s.group(elem, "elems");
                if s.node(elem).kind != "Compound"
                    || s.text(s.role(elem, "type")?) != s.text(ty)
                    || args.len() != fields.len()
                {
                    return Some(false);
                }
                for (&f, &arg) in fields.iter().zip(args) {
                    let t = child(s.role(f, "type")?);
                    let value = child(arg);
                    if self.r.logical_type(t).is_some() {
                        if !self.big_operand(value, depth + 1) {
                            return Some(false);
                        }
                        pending.insert((i, Some(s.text(s.group(f, "names")[0]).to_owned())), value);
                    } else if self.r.native_builtin(t, "string") {
                        if !self.shapes.constant_text(value, depth + 1) {
                            return Some(false);
                        }
                    } else if !self.assertion_operand(value, depth + 1) {
                        return Some(false);
                    }
                }
            } else {
                if !self.logical_operand(child(elem), depth + 1) {
                    return None;
                }
                pending.insert((i, None), child(elem));
            }
        }
        self.uses_runtime = true;
        let kind = Local::NumericCollection(self.numeric_collections.len());
        self.numeric_collections.push(Collection {
            declaration: at,
            through: at,
            row: row.is_some(),
            pending,
            frozen: false,
        });
        Some(self.bind(s.text(*name), kind))
    }

    pub(super) fn defer_collection(&mut self, at: Ref, depth: usize) -> bool {
        self.defer_slots(at, depth) == Some(true)
    }
    fn defer_slots(&mut self, at: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        let stmt = s.role(at.node, "stmt")?;
        let delete = |e| {
            if s.node(e).kind != "ExpressionStatement" {
                return None;
            }
            let call = s.role(e, "expr")?;
            let [arg] = s.group(call, "args") else {
                return None;
            };
            (s.node(call).kind == "Call"
                && self
                    .r
                    .native_builtin(child(s.role(call, "callee")?), "delete"))
            .then_some(*arg)
        };
        let mut loop_delete = None;
        let (owner, slot) = if s.node(stmt).kind == "Range" {
            if s.role(stmt, "init").is_some() || s.role(stmt, "label").is_some() {
                return None;
            }
            let [item] = s.group(stmt, "bindings") else {
                return None;
            };
            let body = s.role(stmt, "body")?;
            let [release] = s.node(body).children.as_ref() else {
                return None;
            };
            let arg = delete(*release)?;
            loop_delete = Some(child(s.role(*release, "expr")?));
            if s.node(*item).kind != "Unary"
                || s.node(*item).op != "&"
                || s.node(body).kind != "Block"
                || s.node(arg).kind != "Ident"
                || s.text(s.role(*item, "expr")?) != s.text(arg)
            {
                return None;
            }
            (child(s.role(stmt, "expr")?), None)
        } else {
            let arg = delete(stmt)?;
            let (index, field) = if s.node(arg).kind == "Selector" {
                (
                    s.role(arg, "expr")?,
                    Some(s.text(s.role(arg, "field")?).to_owned()),
                )
            } else {
                (arg, None)
            };
            if s.node(index).kind != "Index" {
                return None;
            }
            let root = child(s.role(index, "expr")?);
            self.numeric_collection(root)?;
            let i = usize::try_from(
                self.shapes
                    .untyped_integer(child(s.role(index, "index")?), depth + 1)?,
            )
            .ok()?;
            (root, Some((i, field)))
        };
        if slot.is_none() && self.local(owner, Local::GrowingBig(false)) {
            // Defer registrations run in reverse order. Only allow element
            // deletion while the container is still live.
            if !self.deferred.contains(s.text(owner.node)) || !self.direct_number_local(owner, at) {
                return Some(false);
            }
            self.locals
                .insert(s.text(owner.node).into(), Local::GrowingBig(true));
            self.coverage.checked(loop_delete?);
            return Some(true);
        }
        let i = self.numeric_collection(owner)?;
        let col = &self.numeric_collections[i];
        if s.node(col.declaration.node).parent != s.node(at.node).parent {
            return Some(false);
        }
        let through = col.through;
        if slot.is_none() {
            let [value] = s.group(col.declaration.node, "values") else {
                return None;
            };
            if col.row || col.pending.len() != s.group(*value, "elems").len() {
                return Some(false);
            }
        }
        // Registration in a different branch must never discharge a slot.
        // An intervening early exit could skip registration on another path.
        if !self.reaches_number_cleanup(through, at) {
            return Some(false);
        }
        let col = &mut self.numeric_collections[i];
        col.through = at;
        let credit = |coverage: &mut Coverage, site: Ref| {
            if let Some(v @ None) = coverage.reclaimed.get_mut(&site) {
                *v = Some(true);
                coverage.checked(site);
            }
        };
        if let Some(slot) = slot {
            let site = col.pending.remove(&slot)?;
            credit(self.coverage, site);
        } else {
            for (_, site) in col.pending.drain() {
                credit(self.coverage, site);
            }
            self.coverage.checked(loop_delete?);
        }
        Some(true)
    }

    // A copied value has no constructor to alert the procedure-level pass.
    // Keep leaks independent of access safety, and use the exact slot site.
    pub(super) fn finish_collections(&mut self) {
        for c in &self.numeric_collections {
            self.coverage
                .unreleased_numbers
                .extend(c.pending.values().copied());
        }
        for &(decl, site) in &self.collection_results {
            if self.number_cleanups.contains(&decl) {
                if let Some(v @ None) = self.coverage.reclaimed.get_mut(&site) {
                    *v = Some(true);
                }
            } else {
                self.coverage.unreleased_numbers.insert(site);
            }
        }
    }
}
