//! Checked-path allocation arithmetic uses the compiler-owned runtime guards.
use super::*;

impl Lower<'_, '_> {
    // A forwarding wrapper can be proved for the layout of its input: it
    // executes only the reviewed deep clone, with no overload or user effects.
    // This lets the caller use a locally named record. A general fn could
    // branch on nominal identity and must still use exact type equality.
    fn forwards_clone(&mut self, root: NodeId, body: NodeId, slot: &str) -> bool {
        let Some(signature) = self.source.role(root, "type") else {
            return false;
        };
        let fields = |role| {
            self.source.role(signature, role).and_then(|list| {
                let [field] = self.source.node(list).children.as_slice() else {
                    return None;
                };
                if self.source.role(*field, "default").is_some() {
                    return None;
                }
                Some(*field)
            })
        };
        let (Some(param), Some(result)) = (fields("params"), fields("results")) else {
            return false;
        };
        let [name] = self.source.group(param, "names") else {
            return false;
        };
        if self
            .source
            .role(param, "type")
            .is_none_or(|t| self.source.text(t) != format!("${slot}"))
            || self
                .source
                .role(result, "type")
                .is_none_or(|t| self.source.text(t) != slot)
            || !self.source.group(result, "names").is_empty()
        {
            return false;
        }
        let [statement] = self.source.node(body).children.as_slice() else {
            return false;
        };
        let call = match self.source.node(*statement).kind.as_str() {
            "Return" => match self.source.group(*statement, "values") {
                [v] => *v,
                _ => return false,
            },
            "ExpressionStatement" => match self.source.role(*statement, "expr") {
                Some(v) => v,
                None => return false,
            },
            _ => return false,
        };
        let Some(callee) = self
            .source
            .role(call, "callee")
            .map(|node| self.reference(node))
        else {
            return false;
        };
        let [argument] = self.source.group(call, "args") else {
            return false;
        };
        self.source.node(*argument).kind == "Ident"
            && self.source.text(*argument) == self.source.text(*name)
            && crate::evaluation::library_member(self.resolver, callee, "thor:pure").as_deref()
                == Some("clone")
            && crate::privileges::verified_library(self.resolver, callee, "thor:pure")
    }

    fn clone_record_witness(
        &mut self,
        slot: &str,
        typ: &Type,
        names: &mut crate::specialization::TypeCode,
    ) -> Option<String> {
        if !matches!(typ.storage_shape(), Type::Struct(_) | Type::Record(..)) {
            return None;
        }
        let fields = self.resolver.record_fields(typ);
        if fields.is_empty() || fields.len() > 24 {
            return None;
        }
        let mut members = vec![];
        for (name, field) in fields {
            if name == "_" {
                return None;
            }
            members.push((name, names.render(&field, self.resolver).ok()?));
        }
        self.meta = true;
        let meta = format!("{}meta", self.prefix);
        let layout = format!(
            "struct{{{}}}",
            members
                .iter()
                .map(|(n, t)| format!("{n}:{t}"))
                .collect::<Vec<_>>()
                .join(",")
        );
        let sizeof = self.native("size_of");
        let alignof = self.native("align_of");
        let offsetof = self.native("offset_of");
        let mut checks = vec![
            format!("{meta}.type_struct_field_count({slot})=={}", members.len()),
            format!("{sizeof}({slot})=={sizeof}({layout})"),
            format!("{alignof}({slot})=={alignof}({layout})"),
        ];
        for (name, t) in members {
            checks.push(format!("(({offsetof}({slot},{name})=={offsetof}({layout},{name})) when {meta}.type_has_shared_fields({slot},struct{{{name}:{t}}}) else false)"));
        }
        Some(format!(
            "(({}) when {meta}.type_is_struct({slot}) else false)",
            checks.join("&&")
        ))
    }

    pub(crate) fn apply_fn_safety_proofs(&mut self, proofs: &crate::fnsafety::Proofs) -> Result<()> {
        if let Some(callees) = proofs.callback_guards.get(&self.file) {
            self.callback_guards.clone_from(callees);
        }
        let roots = self
            .source
            .nodes
            .iter()
            .enumerate()
            .filter(|(_, n)| n.kind == "Procedure" && n.data["pure"] == true)
            .map(|(i, _)| NodeId(i))
            .collect::<Vec<_>>();
        for root in roots {
            let reference = self.reference(root);
            let slots = crate::fnsafety::generic_slots(reference, self.resolver);
            if slots.is_empty() {
                continue;
            }

            let Some(body) = self.source.role(root, "body") else {
                continue;
            };
            let mut alternatives = vec![];
            let mut scalar_template = None;
            let clone_slot =
                slots.len() == 1 && self.forwards_clone(root, body, slots.first().unwrap());
            if let Some((records, scalars)) =
                crate::fnsafety::readonly_template(reference, self.resolver)
            {
                self.meta = true;
                let signature = self.source.role(root, "type").unwrap();
                let results = self.resolver.fields(self.reference(signature), "results");
                let mut primitive = vec![];
                for (_, annotation) in results {
                    let Some(annotation) = annotation else {
                        primitive.clear();
                        break;
                    };
                    let mut code = self.render(annotation.node, None, true)?.finish().text;
                    let name = self.source.text(annotation.node);
                    if code.trim().is_empty()
                        && self.source.node(annotation.node).kind == "Ident"
                        && slots.contains(name)
                    {
                        // A helper may retain an inline callback separately
                        // from its enclosing declaration's source range.
                        code = name.to_owned();
                    }
                    if code.trim().is_empty() {
                        primitive.clear();
                        break;
                    }
                    let meta = format!("{}meta", self.prefix);
                    primitive.push(format!("({meta}.type_is_numeric({code})||{meta}.type_is_boolean({code})||{meta}.type_is_enum({code})||{meta}.type_is_bit_set({code}))"));
                }
                if !primitive.is_empty() {
                    let type_of = self.native("type_of");
                    let meta = format!("{}meta", self.prefix);
                    primitive.extend(
                        records
                            .into_iter()
                            .map(|base| format!("{meta}.type_is_struct({type_of}({base}))")),
                    );
                    for operand in scalars {
                        let t = format!("{type_of}({operand})");
                        primitive.push(format!("({meta}.type_is_numeric({t})||{meta}.type_is_boolean({t})||{meta}.type_is_enum({t})||{meta}.type_is_bit_set({t}))"));
                    }
                    alternatives.push(format!("({})", primitive.join("&&")));
                }
            }
            let first_instance = alternatives.len();
            for bindings in proofs.instances.get(&reference).into_iter().flatten() {
                let mut names = crate::specialization::TypeCode::new(self.file, Some(reference));
                let mut conditions = vec![];
                for slot in &slots {
                    let Some(typ) = bindings.get(slot) else {
                        conditions.clear();
                        break;
                    };
                    let rendered = match typ {
                        Type::Constant(crate::semantics::Constant::Enum(owner, value)) => names
                            .render(&Type::Enum(*owner), self.resolver)
                            .map(|name| format!("{name}({value})")),
                        Type::Constant(crate::semantics::Constant::Text(value)) => {
                            Ok(json!(value).to_string())
                        }
                        _ => names.render(typ, self.resolver),
                    };
                    let Ok(code) = rendered else {
                        if *scalar_template.get_or_insert_with(|| {
                            crate::fnsafety::scalar_template(reference, self.resolver)
                        }) {
                            conditions.push("true".into());
                            continue;
                        }
                        if clone_slot {
                            if let Some(witness) = self.clone_record_witness(slot, typ, &mut names)
                            {
                                conditions.push(witness);
                                continue;
                            }
                        }
                        conditions.clear();
                        break;
                    };
                    conditions.push(format!("({slot}=={code})"));
                }
                if conditions.len() != slots.len() {
                    continue;
                }
                for (alias, path) in names.imports {
                    if path == self.resolver.runtime_root().join("big") {
                        self.modules.insert(alias, "thor:big".into());
                    } else {
                        let original = self
                            .source
                            .nodes
                            .iter()
                            .find(|node| {
                                node.kind == "Import"
                                    && format!(
                                        "{}evaluation_type_import_{}",
                                        self.prefix, node.span.start
                                    ) == alias
                            })
                            .and_then(|node| unquote(&node.op).ok())
                            .unwrap_or_else(|| {
                                crate::evaluation::dependency_path(self.source, &path)
                            });
                        self.modules.insert(alias, original);
                    }
                }
                alternatives.push(format!("({})", conditions.join("&&")));
            }
            if alternatives.is_empty()
                && *scalar_template.get_or_insert_with(|| {
                    crate::fnsafety::scalar_template(reference, self.resolver)
                })
            {
                continue;
            }
            // Specializations arrive from a hash set. Preserve the template
            // guard first and emit the proved alternatives in stable order.
            alternatives[first_instance..].sort_unstable();
            let condition = if alternatives.is_empty() {
                "false".into()
            } else {
                alternatives.join("||")
            };
            let token = format!("{}fn_safety_instance_{}_end", self.prefix, root.0);
            self.errors.insert(token.clone(), "fn safety: this generic specialization has no checked ownership/lifetime proof; make its type arguments visible at a checked call site".into());
            self.pure_error_sites.insert(token.clone(), reference);
            let guard = self.g(
                format!("\nwhen !({condition}) {{#panic({})}}\n", json!(token)),
                root,
            );
            self.body_prologues.entry(body).or_default().push(guard);
        }
        Ok(())
    }

    pub(super) fn pure_memory_call(&mut self, id: NodeId) -> Result<Option<Code>> {
        if !self.checked_mode || self.querying != 0 || self.source.node(id).kind != "Call" {
            return Ok(None);
        }
        let reference = self.reference(id);
        let name = crate::purity::builtin_call(self.resolver, reference).or_else(|| {
            crate::borroweval::Evaluator {
                resolver: self.resolver,
                arena: &mut crate::borrowflow::Arena::default(),
            }
            .builtin(reference)
        });
        let Some(name) = name else {
            return Ok(None);
        };
        if !matches!(
            name.as_str(),
            "make" | "append" | "reserve" | "resize" | "pop" | "pop_front"
        ) {
            return Ok(None);
        }
        let callee = self.role(id, "callee")?;
        let module = self.module("pure");
        let mut replacements = vec![(
            self.source.node(callee).span,
            self.g(format!("{module}.checked_{name}"), callee),
        )];
        for arg in self.source.group(id, "args").to_vec() {
            replacements.push((self.source.node(arg).span, self.render(arg, None, false)?));
        }
        Ok(Some(self.splice(id, replacements, vec![])?))
    }
}
