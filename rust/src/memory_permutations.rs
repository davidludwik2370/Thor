//! An element permutation preserves the backing allocation. For shallow rows
//! the same argument works only when every reference has static storage.
use super::*;

impl Check<'_, '_> {
    pub(super) fn row_kind(&self, at: Ref) -> Option<Local> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Ident" {
            return None;
        }
        self.locals
            .get(s.text(at.node))
            .copied()
            .filter(|x| matches!(x, Local::LiteralRows(_) | Local::OwnedRows(_)))
    }

    pub(super) fn row_literal(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Compound" {
            return None;
        }
        let ty = s.role(at.node, "type")?;
        if s.node(ty).kind != "ArrayType"
            || s.role(ty, "len").is_some()
            || !s.node(ty).op.is_empty()
        {
            return None;
        }
        let elem = s.role(ty, "elem")?;
        if s.node(elem).kind != "Ident" || values::number(self.r, Ref { node: elem, ..at }) {
            return None;
        }
        let record = self.record_definition(Ref { node: elem, ..at }, depth + 1)?;
        let text = self.row_layout(record,depth)?;
        for &row in s.group(at.node, "elems") {
            if !self.step(Ref { node: row, ..at }, depth + 1)
                || s.node(row).kind != "Compound"
                || s.role(row, "type").is_some()
            {
                return None;
            }
            let fields = s.group(row, "elems");
            if fields.len() != text.len()
                || !fields.iter().zip(&text).all(|(&node, &string)| {
                    let v = Ref { node, ..at };
                    if string {
                        self.step(v, depth + 2)
                            && s.node(node).kind == "Literal"
                            && s.node(node).op == "string"
                    } else {
                        self.shapes.literal(v, depth + 2)
                    }
                })
            {
                return None;
            }
        }
        Some(record)
    }

    pub(super) fn row_layout(&mut self, record: Ref, depth: usize) -> Option<Vec<bool>> {
        self.row_fields(record,depth).filter(|text|text.contains(&true))
    }
    pub(super) fn row_fields(&mut self, record: Ref, depth: usize) -> Option<Vec<bool>> {
        let src = &self.r.sources[record.file];
        if src.node(record.node).kind != "StructType"
            || has_directive(src.text(record.node), &[])
            || src.role(record.node, "params").is_some()
        {
            return None;
        }
        let mut text = Vec::new();
        for &field in src.node(src.role(record.node, "fields")?).children.iter() {
            let t = Ref {
                node: src.role(field, "type")?,
                ..record
            };
            if !self.step(t, depth + 1)
                || src.role(field, "default").is_some()
                || !src.group(field, "attributes").is_empty()
                || src.node(field).data["using_field"] == true
            {
                return None;
            }
            let string = self.r.native_builtin(t, "string");
            if !string && !values::number(self.r, t) {
                return None;
            }
            for &n in src.group(field, "names") {
                if !self.step(Ref { node: n, ..record }, depth + 1) {
                    return None;
                }
                text.push(string);
            }
        }
        Some(text)
    }

    pub(super) fn row_text(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Selector" {
            return false;
        }
        let Some(idx) = s.role(at.node, "expr") else {
            return false;
        };
        if s.node(idx).kind != "Index" {
            return false;
        }
        let Some(Local::LiteralRows(ty) | Local::OwnedRows(ty)) = s
            .role(idx, "expr")
            .and_then(|node| self.row_kind(Ref { node, ..at }))
        else {
            return false;
        };
        s.role(at.node, "field")
            .and_then(|f| self.record_field(ty, s.text(f), depth + 1))
            .is_some_and(|v| self.r.native_builtin(v, "string"))
            && s.role(idx, "index")
                .is_some_and(|node| self.assertion_operand(Ref { node, ..at }, depth + 1))
    }

    // The SDK may invoke the comparator repeatedly and in either order.
    // Require a closed comparison of by-value inputs. A call, captured value
    // or additional statement must go through a stronger effect proof.
    pub(super) fn comparator(&mut self, at: Ref, row: Option<Ref>, depth: usize) -> bool {
        let Some(p) = self.known_procedure(at, depth + 1) else {
            return false;
        };
        let s = &self.r.sources[p.file];
        let (Some(body), Some(sig)) = (s.role(p.node, "body"), s.role(p.node, "type")) else {
            return false;
        };
        if !self.step(p, depth) || procedure_directive(s.text(p.node)) {
            return false;
        }
        let params = crate::caller_metadata::params(s, sig);
        let [(a, fa), (b, fb)] = params.as_slice() else {
            return false;
        };
        if [fa, fb].iter().any(|&&f| {
            s.role(f, "default").is_some()
                || !s.group(f, "attributes").is_empty()
                || s.node(f).data["variadic"] == true
                || s.node(f).data["using_field"] == true
        }) {
            return false;
        }
        let [ret] = s.node(body).children.as_ref() else {
            return false;
        };
        let [expr] = s.group(*ret, "values") else {
            return false;
        };
        if s.node(*ret).kind != "Return"
            || s.node(*expr).kind != "Binary"
            || !matches!(s.node(*expr).op.as_str(), "<" | ">")
        {
            return false;
        }
        let mut field = None;
        for key in ["left", "right"] {
            let Some(mut v) = s.role(*expr, key) else {
                return false;
            };
            if let Some(ty) = row {
                let (Some(f), Some(base)) = (s.role(v, "field"), s.role(v, "expr")) else {
                    return false;
                };
                if s.node(v).kind != "Selector"
                    || field.is_some_and(|name| name != s.text(f))
                    || !self
                        .record_field(ty, s.text(f), depth + 1)
                        .is_some_and(|t| values::number(self.r, t))
                {
                    return false;
                }
                field = Some(s.text(f));
                v = base;
            }
            if s.node(v).kind != "Ident" || !(s.text(v) == s.text(*a) || s.text(v) == s.text(*b)) {
                return false;
            }
        }
        self.coverage.checked(p);
        true
    }

    // Abstract straight-line slice transformations over the input and one
    // fresh output. Check the selected comparator at each specialization.
    // Never reuse the proof for an override just because the default passed.
    pub(super) fn permuted_result(&mut self, p: Ref, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Call" || !matches!(s.group(at.node, "args").len(), 1 | 2) {
            return None;
        }
        let t = &self.r.sources[p.file];
        let r = |node| Ref { node, ..p };
        let sig = t.role(p.node, "type")?;
        let fields = &t.node(t.role(sig, "params")?).children;
        let [input, compare] = fields.as_ref() else {
            return None;
        };

        let ty = t.role(*input, "type")?;
        if t.node(ty).kind != "PolyType"
            || t.node(p.node).data["pure"] == true
            || !self.step(p, depth)
            || procedure_directive(t.text(p.node))
            || !t.group(p.node, "where").is_empty()
        {
            return None;
        }
        let array = t.role(ty, "specialization")?;
        let elem = t.role(array, "elem")?;
        if t.node(array).kind != "ArrayType"
            || t.role(array, "len").is_some()
            || !t.node(array).op.is_empty()
            || t.node(elem).kind != "PolyType"
            || t.role(elem, "specialization").is_some()
        {
            return None;
        }
        let element = t.text(elem).strip_prefix('$')?;
        let [data] = t.group(*input, "names") else {
            return None;
        };
        let [less] = t.group(*compare, "names") else {
            return None;
        };
        if fields.iter().any(|&f| {
            t.node(f).data["variadic"] == true
                || t.node(f).data["using_field"] == true
                || !t.group(f, "attributes").is_empty()
        }) || t.role(*input, "default").is_some()
        {
            return None;
        }
        let is_slice = |n| {
            t.node(n).kind == "ArrayType"
                && t.role(n, "len").is_none()
                && t.node(n).op.is_empty()
                && t.role(n, "elem")
                    .is_some_and(|e| t.node(e).kind == "Ident" && t.text(e) == element)
        };
        let [res] = t.node(t.role(sig, "results")?).children.as_ref() else {
            return None;
        };
        if !is_slice(t.role(*res, "type")?)
            || t.role(*res, "default").is_some()
            || !t.group(*res, "names").is_empty()
        {
            return None;
        }
        let plan = self.shapes.permutation_inputs(p, at)?;
        let actual = plan.0;
        let callback = match plan.1 {
            Some(c) => c,
            None => r(t.role(*compare, "default")?),
        };
        // Require every supplied expression to be accounted for, including
        // named overrides. Do not look up a default in the caller's locals.
        for &id in s.group(at.node, "args") {
            let node = if s.node(id).kind == "FieldValue" {
                s.role(id, "value")?
            } else {
                id
            };
            let arg = Ref { node, ..at };
            if arg != actual && arg != callback {
                return None;
            }
        }
        let callback = if t
            .role(*compare, "default")
            .is_some_and(|n| r(n) == callback)
            && self.r.sources[callback.file].node(callback.node).kind != "Procedure"
        {
            *self
                .procedures
                .get(&self.shapes.procedure(callback, depth + 1)?)?
        } else {
            callback
        };
        let row = match self.row_kind(actual) {
            Some(Local::LiteralRows(v) | Local::OwnedRows(v)) => Some(v),
            _ if self.live_flat_slice(actual, depth + 1) => None,
            _ => return None,
        };
        if !self.comparator(callback, row, depth + 1) {
            return None;
        }
        let mut owner = None;
        let names = |id, name| t.node(id).kind == "Ident" && t.text(id) == t.text(name);
        let mut returned = false;
        for &stmt in t.node(t.role(p.node, "body")?).children.iter() {
            if !self.step(r(stmt), depth + 1) {
                return None;
            }
            if t.node(stmt).kind == "Other" && comment_group(t, stmt) {
                continue;
            }
            if returned {
                return None;
            }
            match t.node(stmt).kind.as_str() {
                "Declaration"
                    if owner.is_none()
                        && t.node(stmt).mutable
                        && t.role(stmt, "type").is_none()
                        && t.group(stmt, "attributes").is_empty()
                        && crate::scoped::names(t, stmt).is_empty() =>
                {
                    let [dest] = t.group(stmt, "names") else {
                        return None;
                    };
                    let [val] = t.group(stmt, "values") else {
                        return None;
                    };
                    if t.node(*val).kind != "Call"
                        || t.text(*dest) == t.text(*data)
                        || t.text(*dest) == t.text(*less)
                    {
                        return None;
                    }
                    let callee = r(t.role(*val, "callee")?);
                    match t.group(*val, "args") {
                        [arg]
                            if names(*arg, *data)
                                && self.r.library_member(callee, "core:slice").as_deref()
                                    == Some("clone") => {}
                        [ty, len]
                            if self.r.native_builtin(callee, "make")
                                && is_slice(*ty)
                                && t.node(*len).kind == "Call"
                                && self.r.native_builtin(r(t.role(*len, "callee")?), "len")
                                && matches!(t.group(*len,"args"),[arg] if names(*arg,*data)) => {}
                        _ => return None,
                    }
                    owner = Some(*dest);
                }
                "ExpressionStatement" => {
                    let call = t.role(stmt, "expr")?;
                    let [dest, arg] = t.group(call, "args") else {
                        return None;
                    };
                    if t.node(call).kind != "Call" || !names(*dest, owner?) {
                        return None;
                    }
                    let callee = r(t.role(call, "callee")?);
                    if !(self.r.native_builtin(callee, "copy") && names(*arg, *data)
                        || self.r.library_member(callee, "core:slice").as_deref()
                            == Some("sort_by")
                            && names(*arg, *less))
                    {
                        return None;
                    }
                    self.coverage.checked(r(call));
                }
                "Return" if matches!(t.group(stmt,"values"),[v] if names(*v,owner?)) => {
                    returned = true
                }
                _ => return None,
            }
        }
        if !returned {
            return None;
        }
        self.coverage.checked(at);
        self.coverage.checked(p);
        Some(row.map(Local::OwnedRows).unwrap_or(Local::SliceOwner))
    }
}
