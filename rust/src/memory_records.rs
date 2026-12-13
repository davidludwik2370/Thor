//! An inline record can contain opaque pointer slots alongside ordinary fields.
//! Validate its initialization and each projection without classifying the
//! entire record or its pointers as reference-free.
use super::*;

impl Check<'_, '_> {
    // A substituted constant record has no runtime producer. Limit its
    // projections to inline fields, excluding pointers and owned headers.
    pub(super) fn inline_constant_field(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        let base = Ref {
            node: s.role(at.node, "expr")?,
            ..at
        };
        let record = self.shapes.folded_record(values::constant(self.r, base)?)?;
        if !self.shapes.plain(record, depth + 1) {
            return None;
        }
        self.record_field(record, s.text(s.role(at.node, "field")?), depth + 1)
    }

    pub(super) fn numeric_type(&self, at: Ref) -> bool {
        values::number(self.r, at)
            || values::constant(self.r, at).is_some_and(|ty| {
                let s = &self.r.sources[ty.file];
                s.node(ty.node).kind == "DistinctType"
                    && s.role(ty.node, "type")
                        .is_some_and(|node| values::number(self.r, Ref { node, ..ty }))
            })
    }

    pub(super) fn record_definition(&mut self, mut ty: Ref, mut depth: usize) -> Option<Ref> {
        while self.r.sources[ty.file].node(ty.node).kind == "Ident" {
            if !self.step(ty, depth) {
                return None;
            }
            ty = values::constant(self.r, ty)?;
            depth += 1;
        }
        Some(ty)
    }

    pub(super) fn zero_record(&mut self, ty: Ref, depth: usize) -> bool {
        if let Some(&result) = self.zero_records.get(&ty) {
            return result;
        }
        if !self.step(ty, depth) {
            return false;
        }
        let s = &self.r.sources[ty.file];
        let child = |node| Ref { node, ..ty };
        let ok = match s.node(ty.node).kind.as_str() {
            "Ident" => {
                values::number(self.r, ty)
                    || values::constant(self.r, ty).is_some_and(|v| self.zero_record(v, depth + 1))
            }
            "PointerType" => true, // nil initially. Reading the target needs an independent proof.
            "StructType" => {
                s.role(ty.node, "params").is_none()
                    && !has_directive(s.text(ty.node), &[])
                    && s.role(ty.node, "fields").is_some_and(|fields| {
                        s.node(fields).children.iter().all(|&f| {
                            comment_group(s, f)
                                || s.node(f).kind == "Field"
                                    && s.node(f).data["using_field"] != true
                                    && s.role(f, "default").is_none()
                                    && s.group(f, "attributes").is_empty()
                                    && s.role(f, "type")
                                        .is_some_and(|t| self.zero_record(child(t), depth + 1))
                        })
                    })
            }
            "ArrayType" => {
                s.node(ty.node).op.is_empty()
                    && s.role(ty.node, "len")
                        .is_some_and(|n| self.shapes.untyped_integer(child(n), depth + 1).is_some())
                    && s.role(ty.node, "elem")
                        .is_some_and(|n| self.zero_record(child(n), depth + 1))
            }
            _ => self.shapes.plain(ty, depth + 1),
        };
        self.zero_records.insert(ty, ok);
        ok
    }

    fn field_entry(&mut self, ty: Ref, name: &str, depth: usize) -> Option<(Ref, Ref)> {
        let ty = self.record_definition(ty, depth)?;
        let s = &self.r.sources[ty.file];
        if s.node(ty.node).kind != "StructType" {
            return None;
        }
        if !self.record_fields.contains_key(&ty) {
            let mut fields = HashMap::new();
            for &f in s.node(s.role(ty.node, "fields")?).children.iter() {
                if !self.step(ty, depth + 1) {
                    return None;
                }
                for &n in s.group(f, "names") {
                    if !self.step(Ref { node: n, ..ty }, depth + 1) {
                        return None;
                    }
                    fields.insert(
                        s.text(n).to_owned(),
                        (
                            Ref { node: n, ..ty },
                            Ref {
                                node: s.role(f, "type")?,
                                ..ty
                            },
                        ),
                    );
                }
            }
            self.record_fields.insert(ty, fields);
        }
        self.record_fields.get(&ty)?.get(name).copied()
    }

    pub(super) fn record_field(&mut self, ty: Ref, name: &str, depth: usize) -> Option<Ref> {
        Some(self.field_entry(ty, name, depth)?.1)
    }
    pub(super) fn aggregate_definition(&mut self, ty: Ref, depth: usize) -> Option<Ref> {
        let ty = self.record_definition(ty, depth)?;
        matches!(
            self.r.sources[ty.file].node(ty.node).kind.as_str(),
            "ArrayType" | "StructType"
        )
        .then_some(ty)
    }

    // Keep pointer-valued fields opaque. A selector may implicitly dereference
    // an actual procedure borrow, but never a pointer just loaded from storage.
    pub(super) fn record_part(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        let child = |key| s.role(at.node, key).map(|node| Ref { node, ..at });
        match s.node(at.node).kind.as_str() {
            "Ident" => match self.locals.get(s.text(at.node)) {
                Some(
                    Local::Record(ty)
                    | Local::RecordParam(ty)
                    | Local::RecordView(ty)
                    | Local::RecordRoot(ty)
                    | Local::RefinedRecord(ty, _),
                ) => Some(*ty),
                _ => {
                    let p = self.r.symbols[self.r.symbol(at)?].projection.as_ref()?;
                    if !self.promoted.contains(&p.owner) {
                        return None;
                    }
                    let name = self.r.sources[p.owner.file].text(p.owner.node);
                    let (Local::RecordParam(ty) | Local::RefinedRecord(ty, _)) =
                        *self.locals.get(name)?
                    else {
                        return None;
                    };
                    self.record_field(ty, &p.member, depth + 1)
                }
            },
            "Deref" => self
                .record_borrow(child("expr")?)
                .or_else(|| self.live_link(child("expr")?, depth + 1)),
            "Index" | "Selector" => {
                if !self.step(at, depth) {
                    return None;
                }
                let base = child("expr")?;
                let ty = self
                    .record_borrow(base)
                    .or_else(|| self.live_link(base, depth + 1))
                    .or_else(|| self.record_part(base, depth + 1))?;
                if s.node(at.node).kind == "Selector" {
                    self.record_field(ty, s.text(s.role(at.node, "field")?), depth + 1)
                } else {
                    let ty = self.record_definition(ty, depth + 1)?;
                    let src = &self.r.sources[ty.file];
                    (src.node(ty.node).kind == "ArrayType"
                        && src.role(ty.node, "len").is_some()
                        && self.expr(child("index")?, depth + 1))
                    .then(|| src.role(ty.node, "elem").map(|node| Ref { node, ..ty }))
                    .flatten()
                }
            }
            _ => None,
        }
    }

    pub(super) fn record_borrow(&self, at: Ref) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "Ident" {
            if let Some(Local::RecordBorrow(ty) | Local::RootPointer(ty)) =
                self.locals.get(s.text(at.node))
            {
                return Some(*ty);
            }
        }
        None
    }

    pub(super) fn plain_record_part(&mut self, at: Ref, depth: usize) -> bool {
        !self.zero_records.is_empty()
            && self
                .record_part(at, depth)
                .is_some_and(|ty| self.shapes.plain(ty, depth + 1))
    }
}

impl Check<'_, '_> {
    pub(super) fn record_store(&mut self, ty: Ref, rhs: Ref, depth: usize) -> bool {
        if !self.step(rhs, depth) {
            return false;
        }
        if self.shapes.plain(ty, depth + 1) {
            return self.expr(rhs, depth + 1);
        }
        if self.record_part(rhs, depth + 1).is_some() {
            // The native type checker already matched this value to the slot.
            return true;
        }
        let Some(def) = self.record_definition(ty, depth + 1) else {
            return false;
        };
        let d = &self.r.sources[def.file];
        let s = &self.r.sources[rhs.file];
        if d.node(def.node).kind == "PointerType" {
            return self.r.native_builtin(rhs, "nil") || self.root_pointer(rhs, depth + 1);
        }
        if s.node(rhs.node).kind != "Compound" || s.role(rhs.node, "type").is_some() {
            return false;
        }
        let elems = s.group(rhs.node, "elems");
        if elems.is_empty() {
            return self.zero_record(ty, depth + 1);
        }
        if d.node(def.node).kind != "StructType" {
            return false;
        }
        let Some(fields) = d.role(def.node, "fields") else {
            return false;
        };
        let mut slots = d
            .node(fields)
            .children
            .iter()
            .filter_map(|f| {
                d.role(*f, "type")
                    .map(|t| (d.group(*f, "names"), Ref { node: t, ..def }))
            })
            .flat_map(|(names, ty)| names.iter().map(move |_| ty));
        elems.iter().all(|e| {
            let value = Ref { node: *e, ..rhs };
            if s.node(*e).kind == "FieldValue" {
                let Some(name) = s.role(*e, "field") else {
                    return false;
                };
                let Some(slot) = self.record_field(def, s.text(name), depth + 1) else {
                    return false;
                };
                s.role(*e, "value")
                    .is_some_and(|n| self.record_store(slot, Ref { node: n, ..rhs }, depth + 1))
            } else {
                slots
                    .next()
                    .is_some_and(|slot| self.record_store(slot, value, depth + 1))
            }
        })
    }
}

impl Check<'_, '_> {
    pub(super) fn rooted_place(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let base = || s.role(at.node, "expr").map(|node| Ref { node, ..at });
        match s.node(at.node).kind.as_str() {
            "Ident" => matches!(self.locals.get(s.text(at.node)), Some(Local::RecordRoot(_))),
            "Deref" => base().is_some_and(|v| self.record_borrow(v).is_some()),
            "Index" | "Selector" => {
                base().is_some_and(|v| {
                    self.record_borrow(v).is_some() || self.rooted_place(v, depth + 1)
                }) && self.record_part(at, depth + 1).is_some()
            }
            _ => false,
        }
    }

    pub(super) fn root_pointer(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Unary"
            && s.node(at.node).op == "&"
            && s.role(at.node, "expr")
                .is_some_and(|n| self.rooted_place(Ref { node: n, ..at }, depth + 1))
            || s.node(at.node).kind == "Ident"
                && matches!(
                    self.locals.get(s.text(at.node)),
                    Some(Local::RootPointer(_))
                )
    }

    pub(super) fn record_queue_init(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        if s.node(at.node).kind != "Call"
            || !self
                .r
                .native_builtin(child(s.role(at.node, "callee")?), "make")
        {
            return None;
        }
        let [ty, len, cap @ ..] = s.group(at.node, "args") else {
            return None;
        };
        if s.node(*ty).kind != "DynamicArrayType"
            || !s.node(*ty).op.is_empty()
            || s.role(*ty, "capacity").is_some()
        {
            return None;
        }
        let ptr = s.role(*ty, "elem")?;
        if s.node(ptr).kind != "PointerType" {
            return None;
        }
        let ty = child(s.role(ptr, "elem")?);
        if !self.zero_record(ty, depth + 1) {
            return None;
        }
        let arg = |node, name| {
            if s.node(node).kind != "FieldValue" {
                return Some(child(node));
            }
            (s.text(s.role(node, "field")?) == name).then_some(child(s.role(node, "value")?))
        };
        if !(cap.is_empty()
            || matches!(cap,[n] if arg(*n,"cap").is_some_and(|v|self.expr(v,depth+1))))
        {
            return None;
        }
        let count = self.shapes.untyped_integer(arg(*len, "len")?, depth + 1)?;
        match count {
            0 => Some(Local::RecordQueue(ty, false)),
            1 => Some(Local::RecordQueue(ty, true)),
            _ => None,
        }
    }
    pub(super) fn record_queue(&self, at: Ref) -> Option<(Ref, bool)> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Ident" {
            return None;
        }
        match self.locals.get(s.text(at.node)) {
            Some(Local::RecordQueue(ty, unfilled)) => Some((*ty, *unfilled)),
            _ => None,
        }
    }
}

impl Check<'_, '_> {
    fn link_operand(&mut self, at: Ref, depth: usize) -> Option<(Ref, Ref, Ref)> {
        let s = &self.r.sources[at.file];
        let (owner, field) = match s.node(at.node).kind.as_str() {
            "Selector" => (
                Ref {
                    node: s.role(at.node, "expr")?,
                    ..at
                },
                s.text(s.role(at.node, "field")?),
            ),
            "Ident" => {
                let projection = self.r.symbols[self.r.symbol(at)?].projection.as_ref()?;
                if !self.promoted.contains(&projection.owner) {
                    return None;
                }
                (projection.owner, projection.member.as_str())
            }
            _ => return None,
        };
        if s.node(owner.node).kind != "Ident" {
            return None;
        }
        let (Local::Record(ty) | Local::RefinedRecord(ty, _)) =
            *self.locals.get(s.text(owner.node))?
        else {
            return None;
        };
        let (name, link) = self.field_entry(ty, field, depth + 1)?;
        let ty = self.record_definition(link, depth + 1)?;
        let src = &self.r.sources[ty.file];
        (src.node(ty.node).kind == "PointerType").then_some((
            owner,
            name,
            Ref {
                node: src.role(ty.node, "elem")?,
                ..ty
            },
        ))
    }
    pub(super) fn link_type(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        Some(self.link_operand(at, depth)?.2)
    }
    fn live_link(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        let (owner, field, ty) = self.link_operand(at, depth)?;
        let name = self.r.sources[owner.file].text(owner.node);
        (matches!(self.locals.get(name),Some(Local::RefinedRecord(_,f)) if *f==field)
            || self.guard_field(owner, at, depth + 1) == Some(field))
        .then_some(ty)
    }

    // A copy of a record cannot acquire aliases to its own slots. A nearby
    // early exit or loop test can establish a non-nil field of that copy.
    pub(super) fn guard_field(&mut self, owner: Ref, site: Ref, depth: usize) -> Option<Ref> {
        let s = &self.r.sources[site.file];
        if !matches!(self.locals.get(s.text(owner.node)), Some(Local::Record(_)))
            || s.node(owner.node).kind != "Ident"
        {
            return None;
        }
        let (stmt, block) = std::iter::once(site.node)
            .chain(s.ancestors(site.node))
            .zip(s.ancestors(site.node))
            .find(|(_, p)| s.node(*p).kind == "Block")?;
        let siblings = &s.node(block).children;
        // Block children are in source order. Avoid walking from the start
        // of a large block at every guarded access.
        let i = siblings
            .binary_search_by_key(&s.node(stmt).span.start, |n| s.node(*n).span.start)
            .ok()?;
        if siblings[i] != stmt {
            return None;
        }
        let index = i;
        let mut guard = None;
        for &n in siblings[..index].iter().rev() {
            if !self.step(Ref { node: n, ..site }, depth + 1) {
                return None;
            }
            if comment_group(s, n) {
                continue;
            }
            if s.node(n).kind == "If" && s.role(n, "init").is_none() && s.role(n, "else").is_none()
            {
                let body = s.role(n, "body")?;
                let body = if s.node(body).kind == "Block" {
                    let [only] = s.node(body).children.as_ref() else {
                        return None;
                    };
                    *only
                } else {
                    body
                };
                if s.text(body).trim().trim_end_matches(';') != "continue" {
                    return None;
                }
                guard = Some((s.role(n, "cond")?, false));
                break;
            }
            // A direct call which receives only value copies cannot assign to this local.
            let call = s.role(n, "expr")?;
            if s.node(n).kind != "ExpressionStatement"
                || s.node(call).kind != "Call"
                || !s.group(call, "args").iter().all(|v| {
                    matches!(
                        s.node(*v).kind.as_str(),
                        "Literal" | "Ident" | "ImplicitSelector"
                    )
                })
            {
                return None;
            }
            let target = self.called_body(Ref { node: call, ..site }, depth + 1)?;
            if !self.read_only_record_body(target, depth + 1) {
                return None;
            }
        }
        let (mut cond, positive) = guard.or_else(|| {
            let outer = s.node(block).parent?;
            (s.node(outer).kind == "For" && s.role(outer, "body") == Some(block))
                .then_some((s.role(outer, "cond")?, true))
        })?;
        if !positive && s.node(cond).kind == "Binary" && s.node(cond).op == "||" {
            let rhs = s.role(cond, "right")?;
            if std::iter::once(rhs).chain(s.descendants(rhs)).any(|n| {
                !self.step(Ref { node: n, ..site }, depth + 1)
                    || matches!(s.node(n).kind.as_str(), "Call" | "Procedure")
                    || s.node(n).op == "&"
            }) {
                return None;
            }
            cond = s.role(cond, "left")?;
        }
        if s.node(cond).kind != "Binary"
            || s.node(cond).op != if positive { "!=" } else { "==" }
            || !self.r.native_builtin(
                Ref {
                    node: s.role(cond, "right")?,
                    ..site
                },
                "nil",
            )
        {
            return None;
        }
        let (base, field, _) = self.link_operand(
            Ref {
                node: s.role(cond, "left")?,
                ..site
            },
            depth + 1,
        )?;
        (self.r.symbol(base)? == self.r.symbol(owner)?).then_some(field)
    }
    pub(super) fn read_only_record_body(&mut self, target: Ref, depth: usize) -> bool {
        if let Some(&ok) = self.read_only_records.get(&target) {
            return ok;
        }
        let s = &self.r.sources[target.file];
        let ok = s.descendants(target.node).all(|n| {
            self.step(Ref { node: n, ..target }, depth + 1)
                && s.node(n).kind != "Assignment"
                && !(s.node(n).kind == "Unary" && s.node(n).op == "&")
                && (s.node(n).kind != "Call"
                    || s.role(n, "callee").is_some_and(|c| {
                        let callee = Ref { node: c, ..target };
                        values::number(self.r, callee)
                            || self.raylib
                                && matches!(
                                    self.r.library_member(callee, "vendor:raylib").as_deref(),
                                    Some("DrawLine" | "DrawCircle" | "DrawRectangle" | "DrawPoly")
                                )
                    }))
        });
        self.read_only_records.insert(target, ok);
        ok
    }
}
