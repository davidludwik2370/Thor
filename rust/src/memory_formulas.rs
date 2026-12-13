//! An elidable predicate cannot borrow the ordinary (effectful) helper
//! contract. Prove each reachable formula using only its own parameters.
//! For an overload set take the intersection, never guess the chosen member.
use super::*;

impl Check<'_, '_> {
    // An elidable argument may read a live slice, but evaluating either
    // bound must also be elidable. Never promote a slice to a plain value.
    pub(super) fn read_input(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Slice" {
            return self.assertion_operand(at, depth);
        }
        let child = |node| Ref { node, ..at };
        self.step(at, depth)
            && s.role(at.node, "expr")
                .is_some_and(|n| self.readable_sequence(child(n)))
            && ["low", "high", "max"].iter().all(|key| {
                s.role(at.node, key)
                    .is_none_or(|v| self.assertion_operand(child(v), depth + 1))
            })
    }
    pub(super) fn read_formula(&mut self, site: Ref, depth: usize) -> bool {
        let s = &self.r.sources[site.file];
        let Some(callee) = s.role(site.node, "callee") else {
            return false;
        };
        let target = Ref {
            node: callee,
            ..site
        };
        let args = s.group(site.node, "args");
        if s.node(site.node).kind != "Call"
            || s.node(site.node).spans.contains_key("ellipsis")
            || !direct_name(self.r, target)
        {
            return false;
        }
        let Some(id) = self.r.symbol(target) else {
            return false;
        };
        let sym = &self.r.symbols[id];
        if !sym.constant || sym.immutable || sym.parameter || sym.result {
            return false;
        }
        let Some(node) = sym.value else { return false };
        let value = Ref {
            node,
            ..sym.reference
        };
        let src = &self.r.sources[value.file];
        // A single field expansion has a native-checked arity. It must
        // come from an already verified inline aggregate. No defaulted
        // parameters are admitted by formula_body, even with expansion.
        let expansion = match args {
            [v] if s.node(*v).kind == "Unary" && s.node(*v).op == "**" => {
                s.role(*v, "expr").map(|node| Ref { node, ..site })
            }
            _ => None,
        };
        let arity = expansion.is_none().then_some(args.len());
        let ok = match src.node(node).kind.as_str() {
            "ProcedureGroup" => {
                src.node(sym.scope).kind == "File"
                    && !src.node(node).children.is_empty()
                    && src.node(node).children.iter().all(|&n| {
                        let member = Ref { node: n, ..value };
                        src.node(n).kind == "Ident"
                            && self
                                .shapes
                                .procedure(member, depth + 1)
                                .and_then(|decl| self.procedures.get(&decl))
                                .copied()
                                .is_some_and(|p| self.formula_body(p, arity, None, depth + 1))
                    })
            }
            "Procedure" => {
                self.known_procedure(target, depth + 1) == Some(value)
                    && self.formula_body(value, arity, Some(site), depth + 1)
            }
            _ => false,
        };
        if let Some(record) = expansion {
            return ok
                && (self.local(record, Local::Scalar) || self.local(record, Local::Array))
                && self.shapes.resolved_inline(record, None, depth + 1);
        }
        ok && args
            .iter()
            .all(|&n| self.read_input(Ref { node: n, ..site }, depth + 1))
    }
    fn formula_body(
        &mut self,
        p: Ref,
        arity: Option<usize>,
        site: Option<Ref>,
        depth: usize,
    ) -> bool {
        if !self.step(p, depth) {
            return false;
        }
        let s = &self.r.sources[p.file];
        let child = |node| Ref { node, ..p };
        let (Some(sig), Some(body)) = (s.role(p.node, "type"), s.role(p.node, "body")) else {
            return false;
        };
        let (Some(params), Some(result)) = (s.role(sig, "params"), s.role(sig, "results")) else {
            return false;
        };
        let ([out], [prefix @ .., stmt]) = (
            s.node(result).children.as_ref(),
            s.node(body).children.as_ref(),
        ) else {
            return false;
        };
        let [expr] = s.group(*stmt, "values") else {
            return false;
        };
        if !s.node(p.node).parent.is_some_and(|parent| {
            s.node(parent).kind == "Declaration"
                && (plain_local_attributes(s, parent)
                    || s.node(parent)
                        .parent
                        .is_some_and(|id| s.node(id).kind == "File"))
        }) || s.node(*stmt).kind != "Return"
            || !s.group(*out, "attributes").is_empty()
            || s.role(*out, "default").is_some()
            || !s.group(*out, "names").iter().all(|n| s.text(*n) == "_")
            || procedure_directive(s.text(p.node))
        {
            return false;
        }
        let Some(ty) = s.role(*out, "type") else {
            return false;
        };
        // Only a directly resolved call has a specific substitution plan.
        // Do not infer generic element types from the apparent argument syntax.
        let bindings = if prefix.is_empty() {
            None
        } else {
            site.and_then(|site| self.shapes.specialization(p, site))
        };
        let numeric = |ty| {
            bindings
                .as_ref()
                .is_some_and(|b| arrays::numeric_binding(self.r, ty, b))
        };
        let mut names = HashSet::new();
        for &field in s.node(params).children.iter() {
            if s.node(field).kind != "Field"
                || s.role(field, "default").is_some()
                || !s.group(field, "attributes").is_empty()
                || s.node(field).data["using_field"] == true
                || s.node(field).data["variadic"] == true
                || s.group(field, "names").is_empty()
            {
                return false;
            }
            let Some(t) = s.role(field, "type") else {
                return false;
            };
            // A transparent generic identity forwards the already checked
            // inline argument. No other operation is admitted on a type variable.
            if s.node(t).kind == "PolyType"
                && s.role(t, "specialization").is_none()
                && !numeric(child(t))
            {
                return prefix.is_empty()
                    && arity == Some(1)
                    && s.node(params).children.len() == 1
                    && s.role(t, "specialization").is_none()
                    && s.node(ty).kind == "Ident"
                    && s.text(t).strip_prefix('$') == Some(s.text(ty))
                    && matches!(s.group(field,"names"),[name] if s.node(*name).kind=="Ident" && s.node(*expr).kind=="Ident" && s.text(*name)==s.text(*expr));
            }
            let concrete = if s.node(t).kind == "PolyType" && !numeric(child(t)) {
                let Some(base) = s.role(t, "specialization") else {
                    return false;
                };
                if s.node(base).kind != "ArrayType" {
                    return false;
                }
                base
            } else {
                t
            };
            if !numeric(child(concrete))
                && !self.shapes.plain(child(concrete), depth + 1)
                && !self.flat_slice_type(child(concrete), depth + 1)
                && !self.r.native_builtin(child(concrete), "string")
            {
                return false;
            }
            for &n in s.group(field, "names") {
                let name = match s.node(n).kind.as_str() {
                    "Ident" => s.text(n),
                    "PolyType" if s.role(n, "specialization").is_none() => {
                        s.text(n).trim_start_matches('$')
                    }
                    _ => return false,
                };
                if !names.insert(name) {
                    return false;
                }
            }
        }
        if arity.is_some_and(|count| names.len() != count)
            || !self.shapes.plain(child(ty), depth + 1)
        {
            return false;
        }
        for &id in prefix {
            if !self.step(child(id), depth + 1) {
                return false;
            }
            if comment_group(s, id) {
                continue;
            }
            let decl = s.node(id);
            let [name] = s.group(id, "names") else {
                return false;
            };
            if decl.kind != "Declaration"
                || s.node(*name).kind != "Ident"
                || !s.group(id, "attributes").is_empty()
                || !crate::scoped::names(s, id).is_empty()
                || names.contains(s.text(*name))
            {
                return false;
            }
            if !decl.immutable && !decl.mutable {
                // Compile-time declarations do not run here. Only a proven
                // numeric result may also be read by the runtime expression.
                let [value] = s.group(id, "values") else {
                    return false;
                };
                if s.role(id, "type").is_some() {
                    return false;
                }
                if self.shapes.literal(child(*value), depth + 1)
                    || s.node(*value).kind == "Run"
                        && s.role(*value, "expr")
                            .and_then(|call| self.called_body(child(call), depth + 1))
                            .and_then(|f| self.single_result(f))
                            .is_some_and(|result| values::number(self.r, result))
                {
                    names.insert(s.text(*name));
                }
                continue;
            }
            // Fixed lengths are compile-time operands. No initializers,
            // dynamic headers, pointers or default field expressions.
            let Some(t) = s.role(id, "type") else {
                return false;
            };
            if !decl.mutable
                || !s.group(id, "values").is_empty()
                || s.node(t).kind != "ArrayType"
                || !s.node(t).op.is_empty()
                || s.role(t, "len").is_none()
                || !s
                    .role(t, "elem")
                    .is_some_and(|v| numeric(child(v)) || values::number(self.r, child(v)))
            {
                return false;
            }
            names.insert(s.text(*name));
        }
        self.formula_expr(child(*expr), &names, depth + 1)
    }
    fn formula_expr(&mut self, at: Ref, names: &HashSet<&str>, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |node| Ref { node, ..at };
        match n.kind.as_str() {
            "Ident" => names.contains(s.text(at.node)),
            "Literal" => matches!(n.op.as_str(), "integer" | "float" | "rune"),
            "Paren" | "Unary" if n.kind == "Paren" || matches!(n.op.as_str(), "+" | "-" | "!") => s
                .role(at.node, "expr")
                .is_some_and(|v| self.formula_expr(child(v), names, depth + 1)),
            "Binary"
                if matches!(
                    n.op.as_str(),
                    "+" | "-" | "*" | "**" | "/" | "%" | "==" | "!=" | "<" | ">" | "<=" | ">="
                ) =>
            {
                ["left", "right"].iter().all(|k| {
                    s.role(at.node, k)
                        .is_some_and(|id| self.formula_expr(child(id), names, depth + 1))
                })
            }
            "Index" => ["expr", "index"].iter().all(|k| {
                s.role(at.node, k)
                    .is_some_and(|id| self.formula_expr(child(id), names, depth + 1))
            }),
            "Compound" if self.fixed_literal(at) => {
                s.role(at.node, "type")
                    .is_none_or(|t| self.shapes.plain(child(t), depth + 1))
                    && s.group(at.node, "elems")
                        .iter()
                        .all(|&v| self.formula_expr(child(v), names, depth + 1))
            }
            "Call" if !n.spans.contains_key("ellipsis") => {
                let Some(callee) = s.role(at.node, "callee").map(child) else {
                    return false;
                };
                let args = s.group(at.node, "args");
                let known = (values::number(self.r, callee)
                    || self.r.native_builtin(callee, "len"))
                    && args.len() == 1
                    || self
                        .shapes
                        .procedure(callee, depth + 1)
                        .and_then(|decl| self.procedures.get(&decl))
                        .copied()
                        .is_some_and(|p| self.formula_body(p, Some(args.len()), None, depth + 1));
                known
                    && args
                        .iter()
                        .all(|&id| self.formula_expr(child(id), names, depth + 1))
            }
            _ => false,
        }
    }
}
