//! The synchronous map boundary owns its result and joins all workers before
//! returning. A pointer job can only borrow an exclusive fixed-array cell.
//! Keep the proof of the job list separate from the proof of the callback.
use super::*;

impl Check<'_, '_> {
    // A result-type query never executes its operand. Only use the
    // value-only contract when its generic input is also plain.
    pub(super) fn plain_query(&mut self, ty: Ref, depth: usize) -> Option<()> {
        let query = values::constant(self.r, ty)?;
        if !crate::resulttypes::is_query(self.r, query) {
            return None;
        }
        let call = crate::resulttypes::expression(self.r, query)?;
        let s = &self.r.sources[call.file];
        let r = |node| Ref { node, ..call };
        let p = self.known_procedure(r(s.role(call.node, "callee")?), depth + 1)?;
        let [spread] = s.group(call.node, "args") else {
            return None;
        };
        if s.node(*spread).kind != "Unary" || s.node(*spread).op != "**" {
            return None;
        }
        let value = s.role(*spread, "expr")?;
        if s.node(value).kind != "Compound"
            || !self.shapes.plain(r(s.role(value, "type")?), depth + 1)
        {
            return None;
        }
        self.job_formula(p, 0, depth + 1)
    }

    // Pointer-bearing jobs may be kept in a local for dispatch. No general
    // slice operation, escape, or mutation is allowed on this local.
    pub(super) fn action_jobs(&mut self, at: Ref, depth: usize) -> Option<usize> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        if s.node(at.node).kind != "Compound" {
            return None;
        }
        let array = s.role(at.node, "type")?;
        if s.node(array).kind != "ArrayType"
            || !s.node(array).op.is_empty()
            || s.role(array, "len").is_some()
        {
            return None;
        }
        let elem = r(s.role(array, "elem")?);
        let scalar = s.node(elem.node).kind == "PointerType";
        let mut pointers = Vec::new();
        if scalar {
            if !values::number(self.r, r(s.role(elem.node, "elem")?)) {
                return None;
            }
            pointers.push(true);
        } else {
            let ty = self.record_definition(elem, depth + 1)?;
            let t = &self.r.sources[ty.file];
            if t.node(ty.node).kind != "StructType"
                || t.role(ty.node, "params").is_some()
                || has_directive(t.text(ty.node), &[])
            {
                return None;
            }
            for &f in &t.node(t.role(ty.node, "fields")?).children {
                if !self.step(Ref { node: f, ..ty }, depth + 1)
                    || t.node(f).kind != "Field"
                    || t.node(f).data["using_field"] == true
                    || t.role(f, "default").is_some()
                    || !t.group(f, "attributes").is_empty()
                {
                    return None;
                }
                let id = t.role(f, "type")?;
                let ptr = t.node(id).kind == "PointerType";
                let v = if ptr { t.role(id, "elem")? } else { id };
                if !values::number(self.r, Ref { node: v, ..ty }) {
                    return None;
                }
                for &name in t.group(f, "names") {
                    if !self.step(Ref { node: name, ..ty }, depth + 1) {
                        return None;
                    }
                    pointers.push(ptr);
                }
            }
        }
        if !pointers.contains(&true) {
            return None;
        }
        let mut cells = HashSet::new();
        for &row in s.group(at.node, "elems") {
            if !self.step(r(row), depth + 1) {
                return None;
            }
            let fields = if scalar {
                std::slice::from_ref(&row)
            } else {
                if s.node(row).kind != "Compound" || s.role(row, "type").is_some() {
                    return None;
                }
                s.group(row, "elems")
            };
            if fields.len() != pointers.len() {
                return None;
            }
            for (&arg, &pointer) in fields.iter().zip(&pointers) {
                if !self.step(r(arg), depth + 2) {
                    return None;
                }
                if !pointer {
                    if !self.expr(r(arg), depth + 2) {
                        return None;
                    }
                    continue;
                }
                if s.node(arg).kind != "Unary" || s.node(arg).op != "&" {
                    return None;
                }
                let cell = s.role(arg, "expr")?;
                if s.node(cell).kind != "Index" {
                    return None;
                }
                let root = r(s.role(cell, "expr")?);
                if !self.local(root, Local::Array) {
                    return None;
                }
                let owner = &self.r.symbols[self.r.symbol(root)?];
                let ty = owner.annotation?;
                if owner.reference.file != at.file
                    || s.node(ty).kind != "ArrayType"
                    || !values::number(self.r, r(s.role(ty, "elem")?))
                {
                    return None;
                }
                let len = self
                    .shapes
                    .untyped_integer(r(s.role(ty, "len")?), depth + 3)?;
                let index = self
                    .shapes
                    .untyped_integer(r(s.role(cell, "index")?), depth + 3)?;
                let offset = if index < 0 {
                    len.checked_add(index)?
                } else {
                    index
                };
                if !(0..len).contains(&offset) || !cells.insert((owner.name_node, offset)) {
                    return None;
                }
            }
        }
        Some(pointers.iter().filter(|p| **p).count())
    }

    // A closed formula may only read its parameters and update explicitly
    // granted cells. Even a known callback must satisfy this effect check.
    fn job_expr(&mut self, x: Ref, values: &HashSet<NodeId>, depth: usize) -> bool {
        if !self.step(x, depth) {
            return false;
        }
        let s = &self.r.sources[x.file];
        let n = s.node(x.node);
        let part = |k| s.role(x.node, k).map(|node| Ref { node, ..x });
        match n.kind.as_str() {
            "Literal" => matches!(n.op.as_str(), "integer" | "float" | "rune"),
            "Ident" => self.r.symbol(x).is_some_and(|i| {
                values.contains(&self.r.symbols[i].name_node)
                    && self.r.symbols[i].reference.file == x.file
            }),
            "Paren" | "Unary"
                if n.kind == "Paren" || matches!(n.op.as_str(), "-" | "+" | "~" | "!") =>
            {
                part("expr").is_some_and(|v| self.job_expr(v, values, depth + 1))
            }
            "Selector" if n.op == "." => {
                part("expr").is_some_and(|v| self.job_expr(v, values, depth + 1))
            }
            "Binary"
                if matches!(
                    n.op.as_str(),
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
                ["left", "right"]
                    .iter()
                    .all(|k| part(k).is_some_and(|v| self.job_expr(v, values, depth + 1)))
            }
            _ => false,
        }
    }
    pub(super) fn job_formula(&mut self, p: Ref, pointers: usize, depth: usize) -> Option<()> {
        if !self.step(p, depth) {
            return None;
        }
        let s = &self.r.sources[p.file];
        let r = |node| Ref { node, ..p };
        if s.node(p.node).kind != "Procedure" || procedure_directive(s.text(p.node)) {
            return None;
        }
        let sig = s.role(p.node, "type")?;
        let mut generic = HashSet::new();
        let mut values = HashSet::new();
        let mut dest = HashSet::new();
        for &f in &s.node(s.role(sig, "params")?).children {
            if !self.step(r(f), depth + 1)
                || s.node(f).kind != "Field"
                || s.role(f, "default").is_some()
                || !s.group(f, "attributes").is_empty()
                || s.node(f).data["variadic"] == true
                || s.node(f).data["using_field"] == true
            {
                return None;
            }
            let mut ty = s.role(f, "type")?;
            let ptr = s.node(ty).kind == "PointerType";
            if ptr {
                ty = s.role(ty, "elem")?;
            }
            if s.node(ty).kind == "PolyType" {
                let [t] = s.node(ty).children.as_ref() else {
                    return None;
                };
                if s.node(*t).kind != "Ident" || s.text(ty).strip_prefix('$') != Some(s.text(*t)) {
                    return None;
                }
                generic.insert(s.text(*t));
            } else if !generic.contains(s.text(ty)) && !self.shapes.plain(r(ty), depth + 1) {
                return None;
            }
            for &v in s.group(f, "names") {
                if !self.step(r(v), depth + 1) || s.node(v).kind != "Ident" {
                    return None;
                }
                if ptr {
                    dest.insert(v);
                } else {
                    values.insert(v);
                }
            }
        }
        if dest.len() != pointers {
            return None;
        }
        let block = s.role(p.node, "body")?;
        if s.node(block).kind != "Block" {
            return None;
        }
        if pointers == 0 {
            let mut arity = 0;
            for &f in &s.node(s.role(sig, "results")?).children {
                let ty = s.role(f, "type")?;
                if !self.step(r(f), depth + 1)
                    || s.role(f, "default").is_some()
                    || !s.group(f, "attributes").is_empty()
                    || !(generic.contains(s.text(ty)) || self.shapes.plain(r(ty), depth + 1))
                {
                    return None;
                }
                arity += s.group(f, "names").len().max(1);
            }
            let [ret] = s.node(block).children.as_ref() else {
                return None;
            };
            if s.node(*ret).kind != "Return"
                || arity == 0
                || s.group(*ret, "values").len() != arity
                || !s
                    .group(*ret, "values")
                    .iter()
                    .all(|&v| self.job_expr(r(v), &values, depth + 2))
            {
                return None;
            }
        } else {
            if s.role(sig, "results").is_some() {
                return None;
            }
            for &stmt in &s.node(block).children {
                if !self.step(r(stmt), depth + 1) || s.node(stmt).kind != "Assignment" {
                    return None;
                }
                let ([lhs], [rhs]) = (s.group(stmt, "lhs"), s.group(stmt, "rhs")) else {
                    return None;
                };
                if s.node(*lhs).kind != "Deref" || !self.job_expr(r(*rhs), &values, depth + 2) {
                    return None;
                }
                let id = s.role(*lhs, "expr")?;
                if s.node(id).kind != "Ident"
                    || !dest.contains(&self.r.symbols[self.r.symbol(r(id))?].name_node)
                {
                    return None;
                }
            }
        }
        Some(())
    }

    pub(super) fn map_call(&mut self, at: Ref, action: bool, depth: usize) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        if s.node(at.node).kind != "Call"
            || !s
                .role(at.node, "callee")
                .is_some_and(|c| s.text(c).rsplit('.').next() == Some("pmap"))
            || !crate::parallelcompile::is_call(self.r, at)
        {
            return None;
        }
        let [jobs, callback, options @ ..] = s.group(at.node, "args") else {
            return Some(false);
        };
        if s.node(at.node).spans.contains_key("ellipsis") || options.len() > 2 {
            return Some(false);
        }
        let input = r(*jobs);
        let callback = r(*callback);
        let mut allocation_free = false;
        let valid = if action {
            let count = if s.node(*jobs).kind == "Ident" {
                match self.locals.get(s.text(*jobs)) {
                    Some(Local::ExclusiveJobs(n)) => Some(*n),
                    _ => None,
                }
            } else {
                self.action_jobs(input, depth + 1)
            };
            count.is_some_and(|n| {
                self.known_procedure(callback, depth + 1)
                    .is_some_and(|p| self.job_formula(p, n, depth + 1).is_some())
            })
        } else {
            let ready =
                self.live_flat_slice(input, depth + 1) || self.local(input, Local::ArrayOwner);
            ready
                && self.known_procedure(callback, depth + 1).is_some_and(|p| {
                    allocation_free = self.job_formula(p, 0, depth + 1).is_some();
                    allocation_free
                        || self.callback_body(callback, false, depth + 1)
                        || self.worker_body(p, at, None, depth + 1)
                })
        };
        if !valid {
            self.note(at,"Parallel mapping requires live jobs, a known callback and independent worker storage. Check for overlapping destination cells or unverified worker effects.");
            return Some(false);
        }
        for &opt in options {
            let eligible = s.node(opt).kind == "FieldValue"
                && s.role(opt, "field")
                    .zip(s.role(opt, "value"))
                    .is_some_and(|(name, v)| match s.text(name) {
                        "workers" => self.assertion_operand(r(v), depth + 1),
                        "result_type" if !action => self.shapes.plain(r(v), depth + 1),
                        _ => false,
                    });
            if !eligible {
                return Some(false);
            }
        }
        // Only a closed formula can discharge this callback-only question.
        // The output allocation still needs its own cleanup proof. Restrict
        // this credit to the entry body so no other instantiation can differ.
        if allocation_free && !self.in_helper {
            self.coverage.pending_callbacks.remove(&at);
        }
        self.uses_runtime = true;
        self.coverage.checked(at);
        Some(true)
    }
}

impl Check<'_, '_> {
    // The ordinary helper proof checks lifetimes but can allow effects
    // on process-wide state. Also close the set of reachable worker calls
    // over operations on private storage and checked pure functions.
    fn private_calls(&mut self, p: Ref, seen: &mut HashSet<Ref>, depth: usize) -> bool {
        if !self.step(p, depth) {
            return false;
        }
        if !seen.insert(p) {
            return true;
        }
        let s = &self.r.sources[p.file];
        let r = |node| Ref { node, ..p };
        let Some(body) = s.role(p.node, "body") else {
            return false;
        };
        if !s.thor || procedure_directive(s.text(p.node)) {
            return false;
        }
        for id in s.descendants(body) {
            let x = r(id);
            if !self.step(x, depth + 1) {
                return false;
            }
            match s.node(id).kind.as_str() {
                "Implicit" | "Procedure" | "Defer" => return false,
                // Lexical scope alone cannot establish worker isolation.
                // A static local is shared even in a private helper.
                "Declaration" if !plain_local_attributes(s, id) => return false,
                "Ident" => {
                    if self.r.symbol(x).is_some_and(|i| {
                        let sym = &self.r.symbols[i];
                        !sym.constant
                            && (sym.reference.file != p.file
                                || s.node(sym.name_node).span.start < s.node(p.node).span.start
                                || s.node(sym.name_node).span.end > s.node(p.node).span.end)
                    }) {
                        return false;
                    }
                }
                "Call" => {
                    let Some(c) = s.role(id, "callee") else {
                        return false;
                    };
                    let callee = r(c);
                    if [
                        "len", "abs", "min", "max", "pop", "append", "clear", "assert",
                    ]
                    .iter()
                    .any(|name| self.r.native_builtin(callee, name))
                        || values::number(self.r, callee)
                        || self.r.library_member(callee, "core:math/rand").as_deref()
                            == Some("shuffle")
                            && s.group(id, "args").len() == 1
                        || s.node(c).kind == "Paren"
                            && s.role(c, "expr")
                                .is_some_and(|v| s.node(v).kind == "PointerType")
                    {
                        continue;
                    }
                    let Some(target) = self
                        .shapes
                        .procedure(callee, depth + 1)
                        .and_then(|decl| self.procedures.get(&decl).copied())
                    else {
                        return false;
                    };
                    if self.r.sources[target.file].node(target.node).data["pure"] == true
                        && self
                            .proofs
                            .is_some_and(|proof| proof.checked_monomorphic(target))
                    {
                        continue;
                    }
                    if !self.private_calls(target, seen, depth + 1) {
                        return false;
                    }
                }
                _ => {}
            }
        }
        true
    }
    pub(super) fn worker_body(
        &mut self,
        p: Ref,
        at: Ref,
        record: Option<Ref>,
        depth: usize,
    ) -> bool {
        let s = &self.r.sources[p.file];
        let Some(sig) = s.role(p.node, "type") else {
            return false;
        };
        let Some(params) = s.role(sig, "params") else {
            return false;
        };
        let [f] = s.node(params).children.as_ref() else {
            return false;
        };
        if s.node(*f).kind != "Field"
            || s.group(*f, "names").len() != 1
            || s.role(*f, "default").is_some()
            || !s.group(*f, "attributes").is_empty()
            || s.node(*f).data["variadic"] == true
            || s.node(*f).data["using_field"] == true
        {
            return false;
        }
        let mode = match (record, s.role(sig, "results")) {
            (Some(ty), None) => Results::PoolTask(ty),
            (None, Some(list)) => {
                let [result] = s.node(list).children.as_ref() else {
                    return false;
                };
                if s.group(*result, "names").len() > 1
                    || !s.group(*result, "attributes").is_empty()
                    || s.role(*result, "default").is_some()
                    || !s
                        .role(*result, "type")
                        .is_some_and(|node| values::number(self.r, Ref { node, ..p }))
                {
                    return false;
                }
                Results::WorkerValue
            }
            _ => return false,
        };
        self.private_calls(p, &mut HashSet::new(), depth + 1)
            && self.check_helper(p, &[], at, depth + 1, Some(mode))
    }
}
