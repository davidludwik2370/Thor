//! A zero-initialized local collection may exclusively own dynamic buffers in
//! its records. Never treat a record, array header or borrowed element as a
//! scalar. Only operations preserving disjoint ownership can introduce entries.
use super::*;

impl Check<'_, '_> {
    fn nested_schema(&mut self, ty: Ref, depth: usize) -> Option<bool> {
        if !self.step(ty, depth) {
            return None;
        }
        if self.shapes.plain(ty, depth + 1) {
            return Some(false);
        }
        if self.owned_array_type(ty, depth + 1) {
            return Some(true);
        }
        let def = self.record_definition(ty, depth + 1)?;
        if def != ty {
            return self.nested_schema(def, depth + 1);
        }
        let s = &self.r.sources[ty.file];
        if s.node(ty.node).kind != "StructType"
            || s.role(ty.node, "params").is_some()
            || has_directive(s.text(ty.node), &[])
        {
            return None;
        }
        let mut nested = false;
        for &f in s.node(s.role(ty.node, "fields")?).children.iter() {
            if comment_group(s, f) {
                continue;
            }
            if s.node(f).kind != "Field"
                || s.group(f, "names").is_empty()
                || s.node(f).data["using_field"] == true
                || !s.group(f, "attributes").is_empty()
                || s.role(f, "default").is_some()
            {
                return None;
            }
            nested |= self.nested_schema(
                Ref {
                    node: s.role(f, "type")?,
                    ..ty
                },
                depth + 1,
            )?;
        }
        Some(nested)
    }

    pub(super) fn nested_array_element(&mut self, ty: Ref, depth: usize) -> Option<Ref> {
        let s = &self.r.sources[ty.file];
        if s.node(ty.node).kind != "DynamicArrayType"
            || !s.node(ty.node).op.is_empty()
            || s.role(ty.node, "capacity").is_some()
        {
            return None;
        }
        let elem = Ref {
            node: s.role(ty.node, "elem")?,
            ..ty
        };
        let record = self.aggregate_definition(elem, depth + 1)?;
        (self.nested_schema(record, depth + 1) == Some(true)).then_some(record)
    }

    pub(super) fn nested_root(&self, at: Ref) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Ident" {
            return None;
        }
        match self.locals.get(s.text(at.node))? {
            Local::NestedArray(ty) => Some(*ty),
            _ => None,
        }
    }

    // The index can execute arbitrary call expressions only if their effects
    // were checked independently. No collection or child address escapes.
    fn nested_slot(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "Ident" {
            return match self.locals.get(s.text(at.node))? {
                Local::NestedRecord(t) | Local::NestedOwner(t) => Some(*t),
                _ => None,
            };
        }
        let base = Ref {
            node: s.role(at.node, "expr")?,
            ..at
        };
        match s.node(at.node).kind.as_str() {
            "Index" => {
                let ty = self.nested_view(base, depth + 1).or_else(|| {
                    let array = self.nested_slot(base, depth + 1)?;
                    let src = &self.r.sources[array.file];
                    self.owned_array_type(array, depth + 1)
                        .then(|| {
                            src.role(array.node, "elem")
                                .map(|node| Ref { node, ..array })
                        })
                        .flatten()
                })?;
                self.expr(
                    Ref {
                        node: s.role(at.node, "index")?,
                        ..at
                    },
                    depth + 1,
                )
                .then_some(ty)
            }
            "Selector" => {
                let ty = self.nested_slot(base, depth + 1)?;
                self.record_field(ty, s.text(s.role(at.node, "field")?), depth + 1)
            }
            _ => None,
        }
    }
    pub(super) fn nested_record_type(&mut self, t: Ref, depth: usize) -> Option<Ref> {
        let ty = self.aggregate_definition(t, depth + 1)?;
        (self.nested_schema(ty, depth + 1) == Some(true)).then_some(ty)
    }
    pub(super) fn nested_actual(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        let t = self.nested_slot(at, depth + 1)?;
        self.aggregate_definition(t, depth + 1)
    }
    pub(super) fn nested_view(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "Ident" {
            return match self.locals.get(s.text(at.node))? {
                Local::NestedView(t) | Local::NestedArray(t) => Some(*t),
                _ => None,
            };
        }
        if s.node(at.node).kind != "Slice" {
            return None;
        }
        let base = Ref {
            node: s.role(at.node, "expr")?,
            ..at
        };
        let ty = self.nested_view(base, depth + 1)?;
        ["low", "high"]
            .iter()
            .all(|k| {
                s.role(at.node, k)
                    .is_none_or(|node| self.expr(Ref { node, ..at }, depth + 1))
            })
            .then_some(ty)
    }
    pub(super) fn nested_range(&mut self, at: Ref, depth: usize) -> Option<Local> {
        if let Some(ty) = self.nested_view(at, depth + 1) {
            return Some(Local::NestedRecord(ty));
        }
        let s = &self.r.sources[at.file];
        let base = if s.node(at.node).kind == "Slice" {
            if !["low", "high"].iter().all(|k| {
                s.role(at.node, k)
                    .is_none_or(|node| self.expr(Ref { node, ..at }, depth + 1))
            }) {
                return None;
            }
            Ref {
                node: s.role(at.node, "expr")?,
                ..at
            }
        } else {
            at
        };
        let ty = self.nested_slot(base, depth + 1)?;
        self.owned_array_type(ty, depth + 1)
            .then_some(Local::Scalar)
    }
    pub(super) fn mutable_nested_slot(&mut self, mut at: Ref, mut depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        while matches!(s.node(at.node).kind.as_str(), "Selector" | "Index") {
            if !self.step(at, depth) {
                return false;
            }
            let Some(base) = s.role(at.node, "expr") else {
                return false;
            };
            at.node = base;
            depth += 1;
        }
        s.node(at.node).kind == "Ident"
            && matches!(
                self.locals.get(s.text(at.node)),
                Some(Local::NestedArray(_) | Local::NestedOwner(_))
            )
            && !self.loop_phases.iter().any(|(scope, _)| {
                if scope.file != at.file || s.node(scope.node).kind != "Range" {
                    return false;
                }
                let Some(mut root) = s.role(scope.node, "expr") else {
                    return true;
                };
                for _ in 0..values::NESTING_LIMIT {
                    if !matches!(
                        s.node(root).kind.as_str(),
                        "Index" | "Slice" | "Selector" | "Paren"
                    ) {
                        return s.node(root).kind == "Ident"
                            && self.r.symbol(Ref { node: root, ..at }) == self.r.symbol(at);
                    }
                    let Some(base) = s.role(root, "expr") else {
                        return true;
                    };
                    root = base;
                }
                true
            })
    }
    pub(super) fn nested_read(&mut self, at: Ref, depth: usize) -> bool {
        self.nested_slot(at, depth + 1)
            .is_some_and(|t| self.shapes.plain(t, depth + 1))
    }

    pub(super) fn empty_record_value(&mut self, at: Ref, ty: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        // Omitted owner fields are nil. A supplied value may initialize only a
        // checked inline field; no borrowed or copied owner can enter this way.
        s.node(at.node).kind == "Compound"
            && s.role(at.node, "type").is_none_or(|n| {
                self.aggregate_definition(Ref { node: n, ..at }, depth + 1) == Some(ty)
            })
            && s.group(at.node, "elems").iter().all(|&e| {
                let (Some(f), Some(v)) = (s.role(e, "field"), s.role(e, "value")) else {
                    return false;
                };
                s.node(e).kind == "FieldValue"
                    && s.node(f).kind == "Ident"
                    && self
                        .record_field(ty, s.text(f), depth + 1)
                        .is_some_and(|t| self.shapes.plain(t, depth + 1))
                    && self.expr(Ref { node: v, ..at }, depth + 1)
            })
    }

    pub(super) fn nested_op(&mut self, at: Ref, callee: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let name = s.text(callee.node);
        if !matches!(name, "append" | "len") || !self.r.native_builtin(callee, name) {
            return None;
        }
        let args = s.group(at.node, "args");
        let first = Ref {
            node: *args.first()?,
            ..at
        };
        if name == "len" {
            return (self.nested_root(first).is_some()
                || self
                    .nested_slot(first, depth + 1)
                    .is_some_and(|t| self.owned_array_type(t, depth + 1)))
            .then_some(args.len() == 1);
        }
        if s.node(first.node).kind != "Unary" || s.node(first.node).op != "&" {
            return None;
        }
        let target = Ref {
            node: s.role(first.node, "expr")?,
            ..at
        };
        let [_, value] = args else { return None };
        let value = Ref { node: *value, ..at };
        // The append result is a count and an error; handle it only as a
        // discarded statement here. Leaf buffers can only receive inline data.
        let statement = s
            .node(at.node)
            .parent
            .is_some_and(|n| s.node(n).kind == "ExpressionStatement");
        if let Some(ty) = self.nested_root(target) {
            return Some(
                statement
                    && self.mutable_nested_slot(target, depth + 1)
                    && self.empty_record_value(value, ty, depth + 1),
            );
        }
        let ty = self.nested_slot(target, depth + 1)?;
        Some(
            statement
                && self.mutable_nested_slot(target, depth + 1)
                && self.owned_array_type(ty, depth + 1)
                && self.expr(value, depth + 1),
        )
    }

    // A direct helper with exactly one explicit parameter, no hidden default
    // expressions and no returns. Verify the actual body, never its name.
    fn unary_body(&mut self, call: Ref, depth: usize) -> Option<(Ref, usize, Ref)> {
        let p = self.called_body(call, depth + 1)?;
        let s = &self.r.sources[p.file];
        let sig = s.role(p.node, "type")?;
        if procedure_directive(s.text(p.node))
            || s.node(p.node).data["pure"] == true
            || s.role(sig, "results").is_some()
        {
            return None;
        }
        let [f] = s.node(s.role(sig, "params")?).children.as_ref() else {
            return None;
        };
        let [name] = s.group(*f, "names") else {
            return None;
        };
        if s.role(*f, "default").is_some()
            || !s.group(*f, "attributes").is_empty()
            || s.node(*f).data["variadic"] == true
        {
            return None;
        }
        Some((
            Ref {
                node: s.role(p.node, "body")?,
                ..p
            },
            self.r.symbol(Ref { node: *name, ..p })?,
            Ref {
                node: s.role(*f, "type")?,
                ..p
            },
        ))
    }

    // Resolve a projection by parameter/iteration symbol and declared fields.
    pub(super) fn field_path(
        &mut self,
        at: Ref,
        sym: usize,
        ty: Ref,
        depth: usize,
        path: &mut Vec<String>,
    ) -> Option<Ref> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "Ident" {
            return (self.r.symbol(at) == Some(sym)).then_some(ty);
        }
        if s.node(at.node).kind != "Selector" {
            return None;
        }
        let owner = self.field_path(
            Ref {
                node: s.role(at.node, "expr")?,
                ..at
            },
            sym,
            ty,
            depth + 1,
            path,
        )?;
        let name = s.text(s.role(at.node, "field")?);
        let field = self.record_field(owner, name, depth + 1)?;
        path.push(name.to_owned());
        Some(field)
    }

    fn destroy_entry(
        &mut self,
        at: Ref,
        sym: usize,
        ty: Ref,
        depth: usize,
        freed: &mut HashSet<Vec<String>>,
    ) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        match s.node(at.node).kind.as_str() {
            "Other" => comment_group(s, at.node),
            "Block" => s
                .node(at.node)
                .children
                .iter()
                .all(|&n| self.destroy_entry(child(n), sym, ty, depth + 1, freed)),
            "If" => {
                let Some(cond) = s.role(at.node, "cond") else {
                    return false;
                };
                let Some(lhs) = s.role(cond, "left") else {
                    return false;
                };
                let Some(rhs) = s.role(cond, "right") else {
                    return false;
                };
                // Conservative union across arms: even a conditional release
                // prevents a second release later in the same iteration.
                s.role(at.node, "init").is_none()
                    && s.role(at.node, "else").is_none()
                    && s.node(cond).kind == "Binary"
                    && matches!(s.node(cond).op.as_str(), "==" | "!=")
                    && self
                        .field_path(child(lhs), sym, ty, depth + 1, &mut Vec::new())
                        .is_some_and(|f| self.shapes.plain(f, depth + 1))
                    && self.shapes.literal(child(rhs), depth + 1)
                    && s.role(at.node, "body")
                        .is_some_and(|b| self.destroy_entry(child(b), sym, ty, depth + 1, freed))
            }
            "ExpressionStatement" => {
                let Some(call) = s.role(at.node, "expr") else {
                    return false;
                };
                let Some(callee) = s.role(call, "callee") else {
                    return false;
                };
                let [v] = s.group(call, "args") else {
                    return false;
                };
                if s.node(call).kind != "Call" {
                    return false;
                }
                if self.r.native_builtin(child(callee), "delete") {
                    let mut path = Vec::new();
                    let ok = self
                        .field_path(child(*v), sym, ty, depth + 1, &mut path)
                        .is_some_and(|f| self.owned_array_type(f, depth + 1))
                        && freed.insert(path);
                    if ok {
                        self.coverage.checked(child(call));
                    }
                    ok
                } else {
                    if self.r.symbol(child(*v)) != Some(sym) || s.node(*v).kind != "Ident" {
                        return false;
                    }
                    let Some((body, param, t)) = self.unary_body(child(call), depth + 1) else {
                        return false;
                    };
                    let ok = self.aggregate_definition(t, depth + 1) == Some(ty)
                        && self.destroy_entry(body, param, ty, depth + 1, freed);
                    if ok {
                        self.coverage.checked(child(call));
                    }
                    ok
                }
            }
            _ => false,
        }
    }

    fn drains_collection(&mut self, call: Ref, elem: Ref, depth: usize) -> bool {
        let Some((body, param, ty)) = self.unary_body(call, depth + 1) else {
            return false;
        };
        let s = &self.r.sources[body.file];
        let r = |node| Ref { node, ..body };
        let Some(pointee) = s.role(ty.node, "elem") else {
            return false;
        };
        if s.node(ty.node).kind != "PointerType"
            || self.nested_array_element(r(pointee), depth + 1) != Some(elem)
        {
            return false;
        }
        let mut stmts = s
            .node(body.node)
            .children
            .iter()
            .copied()
            .filter(|n| !comment_group(s, *n));
        let (Some(range), Some(reset), None) = (stmts.next(), stmts.next(), stmts.next()) else {
            return false;
        };
        let deref = |n| {
            s.node(n).kind == "Deref"
                && s.role(n, "expr").is_some_and(|id| {
                    s.node(id).kind == "Ident" && self.r.symbol(r(id)) == Some(param)
                })
        };
        let [item] = s.group(range, "names") else {
            return false;
        };
        let Some(symbol) = self.r.symbol(r(*item)) else {
            return false;
        };
        let Some(clear) = s.role(reset, "expr") else {
            return false;
        };
        s.node(range).kind == "Range"
            && s.node(range).op.is_empty()
            && s.node(*item).kind == "Ident"
            && s.role(range, "expr").is_some_and(deref)
            && s.role(range, "init").is_none()
            && s.node(reset).kind == "ExpressionStatement"
            && s.node(clear).kind == "Call"
            && s.role(clear, "callee")
                .is_some_and(|id| self.r.native_builtin(r(id), "clear"))
            && matches!(s.group(clear,"args"),[a] if s.node(*a).kind=="Ident" && self.r.symbol(r(*a))==Some(param))
            && s.role(range, "body").is_some_and(|b| {
                self.destroy_entry(r(b), symbol, elem, depth + 1, &mut HashSet::new())
            })
    }

    pub(super) fn nested_cleanup(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let Some(body) = s.role(at.node, "stmt") else {
            return false;
        };
        let stmts = if s.node(body).kind == "Block" {
            s.node(body).children.as_ref()
        } else {
            std::slice::from_ref(&body)
        };
        let mut deleted = HashSet::new();
        let mut touched = HashSet::new();
        for &n in stmts {
            if comment_group(s, n) {
                continue;
            }
            if !self.step(Ref { node: n, ..at }, depth + 1)
                || s.node(n).kind != "ExpressionStatement"
            {
                return false;
            }
            let Some(call) = s.role(n, "expr") else {
                return false;
            };
            let Some(callee) = s.role(call, "callee") else {
                return false;
            };
            let [arg] = s.group(call, "args") else {
                return false;
            };
            if s.node(call).kind != "Call" {
                return false;
            }
            let delete = self.r.native_builtin(Ref { node: callee, ..at }, "delete");
            let id = if delete {
                *arg
            } else {
                if s.node(*arg).kind != "Unary" || s.node(*arg).op != "&" {
                    return false;
                }
                let Some(id) = s.role(*arg, "expr") else {
                    return false;
                };
                id
            };
            let owner = Ref { node: id, ..at };
            let Some(elem) = self.nested_root(owner) else {
                return false;
            };
            let Some(scope) = self.declaration_block(owner) else {
                return false;
            };
            let name = s.text(id);
            if scope.file != at.file
                || Some(scope.node) != s.node(at.node).parent
                || self.deferred.contains(name)
                || deleted.contains(name)
            {
                return false;
            }
            touched.insert(name.to_owned());
            if delete {
                deleted.insert(name.to_owned());
            } else if !self.drains_collection(Ref { node: call, ..at }, elem, depth + 1) {
                return false;
            } else if self.cleanup.is_some() {self.cleanup_drain(owner,at);}
            self.coverage.checked(Ref { node: call, ..at });
        }
        if touched.is_empty() {
            return false;
        }
        self.deferred.extend(touched);
        true
    }
}
