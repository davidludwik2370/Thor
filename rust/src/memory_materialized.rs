//! Reconstructed #run records and checked fn results own their storage.
//! A header copy permits reads only. The original can schedule one deferred
//! destroy or, for a flat checked fn result, distinct deferred field deletes.
use super::*;

impl Check<'_, '_> {
    // Nested views are restricted to owners already pinned by a deferred
    // delete in an enclosing scope. Such a local cannot be released early,
    // grown or rebound. Neither the row nor its headers may escape.
    pub(super) fn borrowed_rows(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "Index" {
            return self.borrowed_index(at, depth + 1).map(Local::BorrowedRow);
        }
        if s.node(at.node).kind != "Compound" || !s.node(s.node(at.node).parent?).immutable {
            return None;
        }
        let array = s.role(at.node, "type")?;
        if s.node(array).kind != "ArrayType"
            || !s.node(array).op.is_empty()
            || s.role(array, "len").is_some()
        {
            return None;
        }
        let elem = Ref {
            node: s.role(array, "elem")?,
            ..at
        };
        if values::number(self.r, elem) {
            return None;
        }
        let ty = self.record_definition(elem, depth + 1)?;
        let t = &self.r.sources[ty.file];
        if t.node(ty.node).kind != "StructType"
            || t.role(ty.node, "params").is_some()
            || has_directive(t.text(ty.node), &[])
        {
            return None;
        }
        let mut fields = HashMap::new();
        for &f in t.node(t.role(ty.node, "fields")?).children.iter() {
            if !self.step(ty, depth + 1)
                || t.node(f).kind != "Field"
                || t.node(f).data["using_field"] == true
                || t.role(f, "default").is_some()
                || !t.group(f, "attributes").is_empty()
            {
                return None;
            }
            let typ = Ref {
                node: t.role(f, "type")?,
                ..ty
            };
            let slice = self.flat_slice_type(typ, depth + 1);
            if !slice && !values::number(self.r, typ) {
                return None;
            }
            for &name in t.group(f, "names") {
                if !self.step(Ref { node: name, ..ty }, depth + 1) {
                    return None;
                }
                fields.insert(t.text(name), slice);
            }
        }
        if !fields.values().any(|x| *x) {
            return None;
        }
        for &row in s.group(at.node, "elems") {
            if !self.step(Ref { node: row, ..at }, depth + 1)
                || s.node(row).kind != "Compound"
                || s.role(row, "type").is_some()
                || s.group(row, "elems").len() != fields.len()
            {
                return None;
            }
            for &field in s.group(row, "elems") {
                if !self.step(Ref { node: field, ..at }, depth + 2)
                    || s.node(field).kind != "FieldValue"
                {
                    return None;
                }
                let slice = *fields.get(s.text(s.role(field, "field")?))?;
                let value = Ref {
                    node: s.role(field, "value")?,
                    ..at
                };
                if slice {
                    if !self.local(value, Local::SliceOwner)
                        || !self.deferred.contains(s.text(value.node))
                    {
                        return None;
                    }
                } else if !self.assertion_operand(value, depth + 2) {
                    return None;
                }
            }
        }
        Some(Local::BorrowedRows(ty))
    }
    fn borrowed_index(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Index" {
            return None;
        }
        let base = s.role(at.node, "expr")?;
        if s.node(base).kind != "Ident" {
            return None;
        }
        let Local::BorrowedRows(ty) = *self.locals.get(s.text(base))? else {
            return None;
        };
        self.assertion_operand(
            Ref {
                node: s.role(at.node, "index")?,
                ..at
            },
            depth + 1,
        )
        .then_some(ty)
    }
    pub(super) fn borrowed_field(&mut self, at: Ref, slice: bool, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Selector" {
            return false;
        }
        let (Some(base), Some(field)) = (s.role(at.node, "expr"), s.role(at.node, "field")) else {
            return false;
        };
        let ty = if s.node(base).kind == "Ident" {
            let Some(&Local::BorrowedRow(ty)) = self.locals.get(s.text(base)) else {
                return false;
            };
            ty
        } else {
            let Some(ty) = self.borrowed_index(Ref { node: base, ..at }, depth + 1) else {
                return false;
            };
            ty
        };
        self.record_field(ty, s.text(field), depth + 1)
            .is_some_and(|v| {
                if slice {
                    self.flat_slice_type(v, depth + 1)
                } else {
                    values::number(self.r, v)
                }
            })
    }

    pub(super) fn materialized(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        let node = s.node(at.node);
        if !matches!(node.kind.as_str(), "Run" | "Call" | "Ident") {
            return None;
        }
        let decl = node.parent?;
        if !crate::scoped::names(s, decl).is_empty() {
            return None;
        }
        // Neither a record nor its fields can be released early or rebound
        // through this contract. Copies cannot acquire cleanup rights.
        if node.kind == "Ident" {
            return self.tree(at).map(Local::RecordHeader);
        }
        if node.kind == "Call" {
            let [arg] = s.group(at.node, "args") else {
                return None;
            };
            let callee = Ref {
                node: s.role(at.node, "callee")?,
                ..at
            };
            if s.node(at.node).spans.contains_key("ellipsis")
                || s.text(callee.node).rsplit('.').next() != Some("clone")
                || crate::evaluation::library_member(self.r, callee, "thor:pure").as_deref()
                    != Some("clone")
            {
                return None;
            }
            let ty = self.tree(Ref { node: *arg, ..at })?;
            self.coverage.checked(at);
            return Some(Local::Materialized(ty));
        }
        let kind = if self.shapes.folded_string(at) {
            Local::OwnedText
        } else if self.shapes.folded_sequence(at) {
            let call = Ref {
                node: s.role(at.node, "expr")?,
                ..at
            };
            if self.map_call(call,false,depth+1)==Some(true) {
                return Some(Local::SliceOwner);
            }
            let proc = self.called_body(call, depth + 1)?;
            // A folded sequence contains the final value after deferred
            // writes. A single named result has the same materialized
            // layout. This does not relax ordinary view projection rules.
            let (ty, _) = self.single_projection_result(proc)?;
            let shape = &self.r.sources[ty.file];
            if matches!(shape.node(ty.node).kind.as_str(), "DynamicArrayType" | "ArrayType")
                && self.shapes.plain(ty, depth + 1) {
                // A fixed-capacity value lives inline and has no cleanup
                // right. Never classify a dynamic header by its elements.
                Local::Array
            } else if self.owned_array_type(ty, depth + 1) {
                Local::ArrayOwner
            } else if self.flat_slice_type(ty, depth + 1) {
                Local::SliceOwner
            } else {
                return None;
            }
        } else {
            let ty = self.shapes.folded_record(at)?;
            let (_, logical) = self.layout(ty, depth)?;
            // Numeric fields can be replaced. Never expose a shallow
            // RecordHeader for a tree with such a field.
            if logical {
                Local::BigTree(ty)
            } else {
                Local::Materialized(ty)
            }
        };
        self.uses_runtime = true;
        Some(kind)
    }

    fn tree(&self, at: Ref) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Ident" {
            return None;
        }
        match self.locals.get(s.text(at.node))? {
            Local::Materialized(ty) | Local::RecordHeader(ty) => Some(*ty),
            _ => None,
        }
    }

    // For a checked fn, arguments still have to pass checked_fn_call. A
    // single destroy must be scheduled before any other statement can run.
    pub(super) fn destroyed_record(&mut self, ty: Ref, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        let decl = s.node(at.node).parent?;
        if s.node(decl).kind != "Declaration"
            || s.group(decl, "values") != [at.node]
            || !crate::scoped::names(s, decl).is_empty()
        {
            return None;
        }
        let [name] = s.group(decl, "names") else {
            return None;
        };
        let block = s.node(s.node(decl).parent?);
        if block.kind != "Block" {
            return None;
        }
        let next = block
            .children
            .partition_point(|&n| s.node(n).span.start <= s.node(decl).span.start);
        for &id in &block.children[next..] {
            if !self.step(Ref { node: id, ..at }, depth + 1) {
                return None;
            }
            if comment_group(s, id) {
                continue;
            }
            let arg = self.destroyed_local(Ref { node: id, ..at })?;
            if self.r.symbol(Ref { node: arg, ..at })?
                != self.r.symbol(Ref { node: *name, ..at })?
            {
                return None;
            }
            let def = self.record_definition(ty, depth + 1)?;
            self.owned_layout(def, depth + 1)?;
            self.uses_runtime = true;
            return Some(Local::Materialized(def));
        }
        None
    }

    fn strings(&self, ty: Ref) -> bool {
        let s = &self.r.sources[ty.file];
        s.node(ty.node).kind == "ArrayType"
            && s.node(ty.node).op.is_empty()
            && s.role(ty.node, "len").is_none()
            && s.role(ty.node, "elem")
                .is_some_and(|node| self.r.native_builtin(Ref { node, ..ty }, "string"))
    }

    pub(super) fn string_element(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        let Some(seq) = s
            .role(at.node, "expr")
            .filter(|&id| s.node(id).kind == "Selector")
        else {
            return false;
        };
        s.node(at.node).kind == "Index"
            && s.role(seq, "expr")
                .and_then(|id| self.tree(child(id)))
                .is_some_and(|ty| {
                    s.role(seq, "field")
                        .and_then(|id| self.record_field(ty, s.text(id), depth + 1))
                        .is_some_and(|t| self.strings(t))
                })
            && s.role(at.node, "index")
                .is_some_and(|id| self.assertion_operand(child(id), depth + 1))
    }

    pub(super) fn owner_element(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Selector"
            && s.role(at.node, "expr").is_some_and(|id| {
                matches!(self.locals.get(s.text(id)), Some(Local::Materialized(_)))
            })
            && self.materialized_field(at, true, depth + 1)
    }

    fn owned_layout(&mut self, ty: Ref, depth: usize) -> Option<usize> {
        let (count, logical) = self.layout(ty, depth)?;
        (!logical).then_some(count)
    }
    fn layout(&mut self, ty: Ref, depth: usize) -> Option<(usize, bool)> {
        let mut logical = false;
        let t = &self.r.sources[ty.file];
        if t.node(ty.node).kind != "StructType"
            || t.role(ty.node, "params").is_some()
            || has_directive(t.text(ty.node), &[])
        {
            return None;
        }
        let mut owned = 0;
        for &field in t.node(t.role(ty.node, "fields")?).children.iter() {
            if comment_group(t, field) {
                continue;
            }
            if !self.step(Ref { node: field, ..ty }, depth + 1)
                || t.node(field).kind != "Field"
                || t.node(field).data["using_field"] == true
                || !t.group(field, "attributes").is_empty()
                || t.role(field, "default").is_some()
            {
                return None;
            }
            let v = Ref {
                node: t.role(field, "type")?,
                ..ty
            };
            if values::number(self.r, v) {
                continue;
            }
            if self.r.logical_type(v).is_some()
                || self.number_container(v) == Some(Local::EmptyNumbers)
            {
                logical = true;
            } else if !self.r.native_builtin(v, "string")
                && !self.flat_slice_type(v, depth + 1)
                && !self.strings(v)
            {
                return None;
            }
            owned += t.group(field, "names").len();
        }
        (owned > 0).then_some((owned, logical))
    }
    pub(super) fn materialized_field(&mut self, at: Ref, slice: bool, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Selector" {
            return false;
        }
        let (Some(base), Some(field)) = (s.role(at.node, "expr"), s.role(at.node, "field")) else {
            return false;
        };
        if s.node(base).kind != "Ident" {
            return false;
        }
        let Some(&(Local::Materialized(ty) | Local::RecordHeader(ty) | Local::OwnedFields(ty, _))) =
            self.locals.get(s.text(base))
        else {
            return false;
        };
        self.record_field(ty, s.text(field), depth + 1)
            .is_some_and(|v| !slice || self.flat_slice_type(v, depth + 1))
    }
    fn destroyed_local(&self, at: Ref) -> Option<NodeId> {
        let s = &self.r.sources[at.file];
        let stmt = s.role(at.node, "stmt")?;
        let call = s.role(stmt, "expr")?;
        let [arg] = s.group(call, "args") else {
            return None;
        };
        let callee = Ref {
            node: s.role(call, "callee")?,
            ..at
        };
        (s.node(at.node).kind == "Defer"
            && s.node(stmt).kind == "ExpressionStatement"
            && s.node(call).kind == "Call"
            && !s.node(call).spans.contains_key("ellipsis")
            && s.node(*arg).kind == "Ident"
            && crate::evaluation::library_member(self.r, callee, "thor:pure").as_deref()
                == Some("destroy"))
        .then_some(*arg)
    }

    pub(super) fn defer_materialized(&mut self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        let Some(arg) = self.destroyed_local(at) else {
            return false;
        };
        if !matches!(
            self.locals.get(s.text(arg)),
            Some(Local::Materialized(_) | Local::SliceOwner | Local::ArrayOwner)
        ) {
            return false;
        }
        let Some(i) = self.r.symbol(Ref { node: arg, ..at }) else {
            return false;
        };
        let decl = self.r.symbols[i].reference;
        decl.file == at.file
            && s.node(decl.node).parent == s.node(at.node).parent
            && self.deferred.insert(s.text(arg).to_owned())
    }
}

impl Check<'_, '_> {
    // Checked fn results own every returned reference. Verify a complete,
    // duplicate-free prefix of deferred field deletes before binding the
    // record. No other statement can intervene and skip a registration.
    pub(super) fn owned_fields(&mut self, ty: Ref, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        let decl = s.node(at.node).parent?;
        if s.node(decl).kind != "Declaration"
            || s.group(decl, "values") != [at.node]
            || !crate::scoped::names(s, decl).is_empty()
        {
            return None;
        }
        let [name] = s.group(decl, "names") else {
            return None;
        };
        let block = s.node(decl).parent?;
        if s.node(block).kind != "Block" {
            return None;
        }
        let def = self.record_definition(ty, depth + 1)?;
        let count = self.owned_layout(def, depth + 1)?;
        let mut seen = HashSet::new();
        let body = &s.node(block).children;
        let next = body.partition_point(|&n| s.node(n).span.start <= s.node(decl).span.start);
        for &node in &body[next..] {
            let stmt = Ref { node, ..at };
            if !self.step(stmt, depth + 1) {
                return None;
            }
            if comment_group(s, node) {
                continue;
            }
            let (base, field) = self.field_delete(stmt)?;
            if s.text(base) != s.text(*name) || !seen.insert(s.text(field)) {
                return None;
            }
            let t = self.record_field(def, s.text(field), depth + 1)?;
            if !self.r.native_builtin(t, "string") && !self.flat_slice_type(t, depth + 1) {
                return None;
            }
            if seen.len() == count {
                self.uses_runtime = true;
                return Some(Local::OwnedFields(def, node));
            }
        }
        None
    }

    fn field_delete(&self, at: Ref) -> Option<(NodeId, NodeId)> {
        let s = &self.r.sources[at.file];
        let stmt = s.role(at.node, "stmt")?;
        let call = s.role(stmt, "expr")?;
        let [v] = s.group(call, "args") else {
            return None;
        };
        let base = s.role(*v, "expr")?;
        (s.node(at.node).kind == "Defer"
            && s.node(stmt).kind == "ExpressionStatement"
            && s.node(call).kind == "Call"
            && s.node(*v).kind == "Selector"
            && s.node(base).kind == "Ident"
            && self.r.native_builtin(
                Ref {
                    node: s.role(call, "callee")?,
                    ..at
                },
                "delete",
            ))
        .then_some((base, s.role(*v, "field")?))
    }

    pub(super) fn deferred_field(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        let Some((base, _)) = self.field_delete(at) else {
            return false;
        };
        let Some(&Local::OwnedFields(_, end)) = self.locals.get(s.text(base)) else {
            return false;
        };
        s.node(at.node).parent == s.node(end).parent
            && s.node(at.node).span.start <= s.node(end).span.start
    }

    pub(super) fn owned_string_field(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let (Some(base), Some(field)) = (s.role(at.node, "expr"), s.role(at.node, "field")) else {
            return false;
        };
        if s.node(base).kind != "Ident" {
            return false;
        }
        let Some(&(Local::Materialized(ty) | Local::RecordHeader(ty) | Local::OwnedFields(ty, _))) =
            self.locals.get(s.text(base))
        else {
            return false;
        };
        self.record_field(ty, s.text(field), depth + 1)
            .is_some_and(|v| self.r.native_builtin(v, "string"))
    }
}
