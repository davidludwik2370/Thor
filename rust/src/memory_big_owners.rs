//! Logical number reads copy the number. Copying an enclosing record
//! instead copies its header. A borrow is valid only for its generation.
use super::*;

impl Check<'_, '_> {
    fn slot_kind(&self, at: Ref) -> Option<Local> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Ident" {
            return None;
        }
        self.locals.get(s.text(at.node)).copied()
    }
    pub(super) fn direct_number_local(&self, name: Ref, stmt: Ref) -> bool {
        self.declaration_block(name).is_some_and(|b| {
            b.file == stmt.file && Some(b.node) == self.r.sources[stmt.file].node(stmt.node).parent
        })
    }
    pub(super) fn live_record(&self, at: Ref) -> Option<Ref> {
        match self.slot_kind(at)? {
            Local::BigField(field, _) => Some(field),
            Local::ShallowBig(root, version) => match self.slot_kind(root)? {
                Local::BigField(field, current) if current == version => Some(field),
                _ => None,
            },
            _ => None,
        }
    }
    pub(super) fn number_field(&self, at: Ref, own: bool) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Selector" {
            return None;
        }
        let root = Ref {
            node: s.role(at.node, "expr")?,
            ..at
        };
        let field = self.live_record(root)?;
        if own && !matches!(self.slot_kind(root), Some(Local::BigField(..))) {
            return None;
        }
        (s.text(s.role(at.node, "field")?) == self.r.sources[field.file].text(field.node))
            .then_some(root)
    }
    pub(super) fn number_container(&self, ty: Ref) -> Option<Local> {
        let s = &self.r.sources[ty.file];
        let n = s.node(ty.node);
        let field = |k| s.role(ty.node, k).map(|node| Ref { node, ..ty });
        match n.kind.as_str() {
            "MapType"
                if self.r.native_builtin(field("key")?, "string")
                    && self.r.logical_type(field("value")?).is_some() =>
            {
                Some(Local::NumberMap(None))
            }
            "DynamicArrayType"
                if n.op.is_empty()
                    && field("capacity").is_none()
                    && self.r.logical_type(field("elem")?).is_some() =>
            {
                Some(Local::GrowingBig(false))
            }
            "ArrayType"
                if n.op.is_empty()
                    && field("len").is_none()
                    && self.r.logical_type(field("elem")?).is_some() =>
            {
                Some(Local::EmptyNumbers)
            }
            _ => None,
        }
    }
    pub(super) fn tree_number(&mut self, at: Ref, slice: bool, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Selector" {
            return false;
        }
        let (Some(base), Some(field)) = (s.role(at.node, "expr"), s.role(at.node, "field")) else {
            return false;
        };
        let Some(Local::BigTree(ty)) = self.slot_kind(Ref { node: base, ..at }) else {
            return false;
        };
        self.record_field(ty, s.text(field), depth + 1)
            .is_some_and(|t| {
                if slice {
                    self.number_container(t) == Some(Local::EmptyNumbers)
                } else {
                    self.r.logical_type(t).is_some()
                }
            })
    }
    fn subscript(&self, at: Ref) -> Option<(Ref, Ref)> {
        let s = &self.r.sources[at.file];
        (s.node(at.node).kind == "Index").then_some((
            Ref {
                node: s.role(at.node, "expr")?,
                ..at
            },
            Ref {
                node: s.role(at.node, "index")?,
                ..at
            },
        ))
    }
    // Only one definitely occupied key is tracked. After an explicit
    // element release even a replacement could try to release it again.
    fn same_key(&self, key: Ref, expected: Option<Ref>) -> bool {
        let s = &self.r.sources[key.file];
        let n = s.node(key.node);
        n.kind == "Literal"
            && n.op == "string"
            && expected.is_none_or(|v| self.r.sources[v.file].text(v.node) == s.text(key.node))
    }
    pub(super) fn number_index(&mut self, at: Ref, depth: usize, write: bool) -> bool {
        let Some((root, index)) = self.subscript(at) else {
            return false;
        };
        if let Some(Local::NumberMap(Some(key))) = self.slot_kind(root) {
            return !write && self.same_key(index, Some(key));
        }
        let live = match self.slot_kind(root) {
            Some(Local::GrowingBig(true)) => true,
            Some(Local::SortedNumbers) => !write,
            Some(Local::NumericCollection(_)) => self.numeric_collection(root).is_some_and(|i| {
                let c = &self.numeric_collections[i];
                !c.row && (!write || !c.frozen)
            }),
            None => self.tree_number(root, true, depth + 1),
            _ => false,
        };
        live && self.assertion_operand(index, depth + 1)
    }
    pub(super) fn write_number_slot(
        &mut self,
        at: Ref,
        lhs: &[NodeId],
        rhs: &[NodeId],
        depth: usize,
    ) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let ([l], [r]) = (lhs, rhs) else { return None };
        let target = Ref { node: *l, ..at };
        let value = Ref { node: *r, ..at };
        let op = s.node(at.node).op.as_str();
        if !matches!(
            op,
            "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "%%=" | "&=" | "|=" | "~=" | "<<=" | ">>="
        ) {
            return None;
        }
        if let Some(root) = self.number_field(target, true) {
            let Local::BigField(field, _) = self.slot_kind(root)? else {
                return None;
            };
            if !self.direct_number_local(root, at) || !self.big_operand(value, depth + 1) {
                return Some(false);
            }
            self.locals
                .insert(s.text(root.node).into(), Local::BigField(field, at));
            return Some(true);
        }
        if let Some((root, key)) = self.subscript(target) {
            if let Some(Local::NumberMap(prior)) = self.slot_kind(root) {
                if !self.direct_number_local(root, at)
                    || !self.same_key(key, prior)
                    || prior.is_none() && op != "="
                    || !self.big_operand(value, depth + 1)
                {
                    return Some(false);
                }
                // The cleanup key is the first assignment, never the map
                // declaration. Deleting the table cannot discharge its value.
                if prior.is_none() {
                    self.collection_results.push((at, value));
                }
                self.locals.insert(
                    s.text(root.node).into(),
                    Local::NumberMap(Some(prior.unwrap_or(key))),
                );
                return Some(true);
            }
            if self.number_index(target, depth + 1, true) {
                return Some(self.big_operand(value, depth + 1));
            }
        } else if self.tree_number(target, false, depth + 1) {
            return Some(self.big_operand(value, depth + 1));
        }
        None
    }
    pub(super) fn container_action(
        &mut self,
        at: Ref,
        v: Ref,
        c: Ref,
        defer: bool,
        depth: usize,
    ) -> Option<bool> {
        let s = &self.r.sources[v.file];
        let args = s.group(v.node, "args");
        if s.node(v.node).spans.contains_key("ellipsis") {
            return None;
        }
        let child = |node| Ref { node, ..v };
        if !defer && self.r.native_builtin(c, "append") {
            let [dst, values @ ..] = args else {
                return None;
            };
            if s.node(*dst).kind != "Unary" || s.node(*dst).op != "&" {
                return None;
            }
            let root = child(s.role(*dst, "expr")?);
            if !self.local(root, Local::GrowingBig(true)) {
                return None;
            }
            // No view or address into this container can outlive the
            // synchronous value copies, including across reallocation.
            return Some(
                !values.is_empty()
                    && values
                        .iter()
                        .all(|&id| self.big_operand(child(id), depth + 1)),
            );
        }
        let [arg] = args else { return None };
        let owner = child(*arg);
        let kind = self.slot_kind(owner);
        if self.r.native_builtin(c, "delete") {
            if !defer {
                if let Some((root, index)) = self.subscript(owner) {
                    if let Some(Local::NumberMap(Some(key))) = self.slot_kind(root) {
                        if !self.direct_number_local(root, at) || !self.same_key(index, Some(key)) {
                            return Some(false);
                        }
                        let index_node = s.node(key.node).parent?;
                        let store = child(s.node(index_node).parent?);
                        if s.node(store.node).kind == "Assignment"
                            && self.reaches_number_cleanup(store, at)
                        {
                            self.number_cleanups.insert(store);
                        }
                        self.locals
                            .insert(s.text(root.node).into(), Local::ReleasedBig);
                        self.coverage.checked(v);
                        return Some(true);
                    }
                }
            }
            if !matches!(
                kind,
                Some(Local::GrowingBig(false) | Local::NumberMap(_) | Local::SortedNumbers)
            ) {
                return None;
            }
        } else if !matches!(kind, Some(Local::BigField(..) | Local::BigTree(_)))
            || crate::evaluation::library_member(self.r, c, "thor:pure").as_deref()
                != Some("destroy")
        {
            return None;
        }
        if !defer
            || !self.direct_number_local(owner, at)
            || !self.deferred.insert(s.text(*arg).into())
        {
            return Some(false);
        }
        self.coverage.checked(v);
        self.record_number_cleanup(owner, at);
        Some(true)
    }
}

impl Check<'_, '_> {
    // The record is sealed: no assignments to the field, no indirect
    // writes, and no other use of the receiver is admitted. Only the actual
    // procedure in the initializer, never the signature alone, is evidence.
    pub(super) fn number_callback(&mut self, v: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[v.file];
        let [id] = s.group(v.node, "elems") else {
            return None;
        };
        if s.node(*id).kind != "Ident" {
            return None;
        }
        let ty = Ref {
            node: s.role(v.node, "type")?,
            ..v
        };
        let def = values::constant(self.r, ty)?;
        let t = &self.r.sources[def.file];
        if t.node(def.node).kind != "StructType"
            || t.role(def.node, "params").is_some()
            || has_directive(t.text(def.node), &[])
        {
            return None;
        }
        let [f] = t.node(t.role(def.node, "fields")?).children.as_ref() else {
            return None;
        };
        let [field] = t.group(*f, "names") else {
            return None;
        };
        if t.role(*f, "default").is_some()
            || !t.group(*f, "attributes").is_empty()
            || t.node(*f).data["using_field"] == true
            || t.node(t.role(*f, "type")?).kind != "ProcedureType"
        {
            return None;
        }
        let p = self.known_procedure(Ref { node: *id, ..v }, depth + 1)?;
        let proc = &self.r.sources[p.file];
        let sig = proc.role(p.node, "type")?;
        let [result] = proc.node(proc.role(sig, "results")?).children.as_ref() else {
            return None;
        };
        self.r.logical_type(Ref {
            node: proc.role(*result, "type")?,
            ..p
        })?;
        Some(Local::NumberMethod(
            Ref {
                node: *field,
                ..def
            },
            p,
        ))
    }
    pub(super) fn number_method(
        &mut self,
        v: Ref,
        c: Ref,
        args: &[NodeId],
        depth: usize,
    ) -> Option<bool> {
        let s = &self.r.sources[v.file];
        if s.node(c.node).kind != "Selector"
            || s.node(c.node).op != "->"
            || s.node(v.node).spans.contains_key("ellipsis")
        {
            return None;
        }
        let Local::NumberMethod(field, p) = self.slot_kind(Ref {
            node: s.role(c.node, "expr")?,
            ..v
        })?
        else {
            return None;
        };
        if self.r.sources[field.file].text(field.node) != s.text(s.role(c.node, "field")?)
            || !self.step(p, depth)
        {
            return None;
        }
        let t = &self.r.sources[p.file];
        if !t.thor || procedure_directive(t.text(p.node)) {
            return None;
        }
        let sig = t.role(p.node, "type")?;
        let [result] = t.node(t.role(sig, "results")?).children.as_ref() else {
            return None;
        };
        let [ret] = t.node(t.role(p.node, "body")?).children.as_ref() else {
            return None;
        };
        let [value] = t.group(*ret, "values") else {
            return None;
        };
        if t.node(*ret).kind != "Return"
            || t.role(*result, "default").is_some()
            || !t.group(*result, "attributes").is_empty()
            || self
                .r
                .logical_type(Ref {
                    node: t.role(*result, "type")?,
                    ..p
                })
                .is_none()
        {
            return None;
        }
        let mut names = HashSet::new();
        for (i, &f) in t.node(t.role(sig, "params")?).children.iter().enumerate() {
            if !self.step(Ref { node: f, ..p }, depth + 1)
                || !t.group(f, "attributes").is_empty()
                || t.role(f, "default").is_some()
                || t.node(f).data["using_field"] == true
                || t.node(f).data["variadic"] == true
            {
                return None;
            }
            let ty = t.role(f, "type")?;
            if i == 0 {
                if t.node(ty).kind != "PointerType" || t.group(f, "names").len() != 1 {
                    return None;
                }
            } else {
                self.r.logical_type(Ref { node: ty, ..p })?;
                for &name in t.group(f, "names") {
                    if !self.step(Ref { node: name, ..p }, depth + 1)
                        || t.node(name).kind != "Ident"
                        || !names.insert(t.text(name))
                    {
                        return None;
                    }
                }
            }
        }
        Some(
            !args.is_empty()
                && names.len() == args.len()
                && args
                    .iter()
                    .all(|&id| self.big_operand(Ref { node: id, ..v }, depth + 1))
                && Self::number_formula(self, Ref { node: *value, ..p }, &names, depth + 1),
        )
    }
}
