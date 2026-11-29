//! Iterative proof for deep scalar-only call graphs. No reference, allocation,
//! cleanup or address operation is admitted; purity remains checked separately.
use super::*;

/// A caller-local type cannot be named from a package-level guard. A direct
/// graph whose arguments are scalars or type identities, and whose operations
/// only inspect type size or compute scalar values, is independent of that name.
/// Check both compile-time branches, including nested #run expressions.
pub(crate) fn scalar_template(root: Ref, r: &mut Resolver<'_>) -> bool {
    let mut pending = vec![root];
    let mut seen = HashSet::new();
    while let Some(procedure) = pending.pop() {
        if !seen.insert(procedure) {
            continue;
        }
        if seen.len() > 64 {
            return false;
        }
        let source = &r.sources[procedure.file];
        let (Some(signature), Some(body)) = (
            source.role(procedure.node, "type"),
            source.role(procedure.node, "body"),
        ) else {
            return false;
        };
        let mut params = BTreeSet::new();
        for role in ["params", "results"] {
            let Some(fields) = source.role(signature, role) else {
                return false;
            };
            for &field in &source.node(fields).children {
                let Some(typ) = source.role(field, "type") else {
                    return false;
                };
                if source.role(field, "default").is_some() {
                    return false;
                }
                let at = Ref {
                    node: typ,
                    ..procedure
                };
                if !(role == "params"
                    && source.node(typ).kind == "TypeidType"
                    && source.node(typ).children.is_empty())
                    && !["int", "bool"]
                        .into_iter()
                        .any(|name| r.native_builtin(at, name))
                {
                    return false;
                }
                if role == "params" {
                    params.extend(
                        source
                            .group(field, "names")
                            .iter()
                            .map(|id| source.text(*id).trim_start_matches('$')),
                    );
                }
            }
        }
        for (index, node) in source.descendants(body).enumerate() {
            if index >= 256 {
                return false;
            }
            let ast = source.node(node);
            let at = Ref { node, ..procedure };
            match ast.kind.as_str() {
                "Block" | "Return" | "When" | "Run" | "Paren" | "ExpressionStatement" => {}
                "Literal"
                    if source
                        .text(node)
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_digit()) => {}
                "Ident"
                    if params.contains(source.text(node))
                        || ast
                            .parent
                            .is_some_and(|p| source.role(p, "callee") == Some(node)) => {}
                "Unary" if matches!(ast.op.as_str(), "+" | "-" | "!" | "~") => {}
                "Binary"
                    if matches!(
                        ast.op.as_str(),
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
                    ) => {}
                "Call" => {
                    let Some(node) = source.role(node, "callee") else {
                        return false;
                    };
                    let callee = Ref { node, ..at };
                    if r.native_builtin(callee, "size_of") {
                        continue;
                    }
                    let Some(target) = direct_procedure(r, callee) else {
                        return false;
                    };
                    pending.push(target);
                }
                _ => return false,
            }
        }
    }
    true
}

impl Check<'_, '_> {
    pub(super) fn scalar_graph(&mut self, root: Ref, bindings: &Substitutions) -> bool {
        let key = (root, bindings.clone());
        if let Some(result) = self.scalar_proofs.get(&key) {
            return *result;
        }
        let mut pending = vec![key.clone()];
        let mut seen = HashSet::new();
        let valid = (|| {
            while let Some((procedure, bindings)) = pending.pop() {
                if !seen.insert((procedure, bindings.clone())) {
                    continue;
                }
                if seen.len() > 512 {
                    return false;
                }
                if self.scalar_proofs.get(&(procedure, bindings.clone())) == Some(&true) {
                    continue;
                }
                let Some(signature) = self.role(procedure, "type") else {
                    return false;
                };
                let fields = self
                    .r
                    .fields(signature, "params")
                    .into_iter()
                    .chain(self.r.fields(signature, "results"))
                    .collect::<Vec<_>>();
                if fields.iter().any(|(_, t)| {
                    t.is_none_or(|t| {
                        let typ = self.r.specialized_type(t, &bindings);
                        !typ.numeric()
                            && !matches!(typ.storage_shape(),Type::Scalar{name,..} if name=="bool")
                    })
                }) {
                    return false;
                }
                if crate::purity::llvm_primitive(self.r, procedure) {
                    continue;
                }
                let Some(body) = self.role(procedure, "body") else {
                    return false;
                };
                let source = &self.r.sources[procedure.file];
                let mut nodes = source.descendants(body.node).collect::<Vec<_>>();
                for group in ["params", "results"] {
                    if let Some(fields) = source.role(signature.node, group) {
                        for field in &source.node(fields).children {
                            if let Some(default) = source.role(*field, "default") {
                                nodes.push(default);
                                nodes.extend(source.descendants(default));
                            }
                        }
                    }
                }
                if nodes.len() > 256 {
                    return false;
                }
                for node in nodes {
                    let at = Ref { node, ..procedure };
                    match self.kind(at) {
                        "Block"
                        | "Return"
                        | "ExpressionStatement"
                        | "Ident"
                        | "Literal"
                        | "Paren"
                        | "Binary" => {}
                        "Unary"
                            if matches!(
                                self.r.sources[at.file].node(node).op.as_str(),
                                "+" | "-" | "!" | "~"
                            ) => {}
                        "Call" => {
                            let Some(callee) = self.role(at, "callee") else {
                                return false;
                            };
                            if crate::purity::deterministic_intrinsic(self.r, callee).is_some() {
                                continue;
                            }
                            if crate::purity::builtin_call(self.r, at).is_some_and(|n| {
                                matches!(
                                    n.as_str(),
                                    "len"
                                        | "cap"
                                        | "size_of"
                                        | "align_of"
                                        | "offset_of"
                                        | "type_of"
                                        | "typeid_of"
                                        | "min"
                                        | "max"
                                        | "abs"
                                        | "clamp"
                                )
                            }) {
                                continue;
                            }
                            let plans = self.r.call_plans(at, &bindings);
                            if plans.is_empty()
                                || plans
                                    .iter()
                                    .any(|plan| self.kind(plan.procedure) != "Procedure")
                            {
                                return false;
                            }
                            pending.extend(
                                plans
                                    .into_iter()
                                    .map(|plan| (plan.procedure, plan.bindings)),
                            );
                        }
                        _ => return false,
                    }
                }
            }
            true
        })();
        if valid {
            for key in seen {
                self.scalar_proofs.insert(key, true);
            }
            crate::profile::count("fn_safety.scalar_graph_proofs", 1);
        } else {
            self.scalar_proofs.insert(key, false);
        }
        valid
    }
}
