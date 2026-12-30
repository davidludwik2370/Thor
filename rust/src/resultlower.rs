//! Lower result type queries and ordinary generic procedures that use a query
//! as a type-parameter default. The runtime procedure keeps its normal body.
use super::*;
use crate::resulttypes::{self, Results};
use crate::semantics::Substitutions;

impl Lower<'_, '_> {
    fn computed_callee(&self, callee: NodeId) -> bool {
        matches!(self.source.node(self.unparen(callee)).kind.as_str(),
            "Call" | "Index" | "Deref" | "Ternary" | "WhenExpr" | "SwitchExpr" | "CompileSwitchExpr")
    }
    // procedure_of specializes a named declaration. A computed callee has
    // no declaration at that site, but its value already has a concrete ABI.
    pub(super) fn call_type_query(&mut self, call: NodeId) -> Result<Code> {
        let callee = self.unparen(self.role(call, "callee")?);
        let type_of = self.native("type_of");
        if self.computed_callee(callee) {
            let target = self.query_value(callee)?;
            return Ok(Code::concat([self.g(format!("{type_of}("), call), target, self.g(")", call)]));
        }
        self.meta = true;
        let witness = self.comp_witness_sites.remove(&call);
        let expression = self.query_value(call);
        if witness { self.comp_witness_sites.insert(call); }
        let expression = expression?;
        Ok(Code::concat([self.g(format!("{type_of}({}meta.procedure_of(", self.prefix), call),
            expression, self.g("))", call)]))
    }
    fn result_literal(&mut self, callback: Ref) -> Result<Option<Code>> {
        if callback.file != self.file {
            return Ok(None);
        }
        let node = self.unparen(callback.node);
        if self.source.node(node).kind != "Procedure" {
            return Ok(None);
        }
        let checked_callback = self.borrowing.callbacks.contains(&self.reference(node))
            && self.source.node(node).data["pure"] != true;
        if checked_callback {
            self.emitting_callbacks.insert(node);
            self.prepare_pure(self.reference(node), true)?;
        }
        let name = format!("{}result_callback_{}", self.prefix, node.0);
        let body = self.render(node, None, false);
        if checked_callback {
            self.emitting_callbacks.remove(&node);
        }
        let body = body?;
        let declaration = Code::concat([
            self.g(format!("\n{name} :: "), node),
            body,
            self.g("\n", node),
        ]);
        self.helpers.insert(
            (
                self.helper_scope(callback.node),
                self.prefix.clone(),
                name.clone(),
            ),
            declaration,
        );
        Ok(Some(self.g(name, callback.node)))
    }
    fn result_error(&self, id: NodeId, message: &str) -> Error {
        Error::at(self.source, self.source.node(id).span, message)
    }
    fn result_type_code(&mut self, id: NodeId, call: Code, results: &Results) -> Result<Code> {
        self.meta = true;
        let type_of = self.native("type_of");
        let signature = Code::concat([
            self.g(format!("{type_of}({}meta.procedure_of(", self.prefix), id),
            call,
            self.g("))", id),
        ]);
        self.result_signature_code(id, signature, results)
    }

    fn result_signature_code(
        &mut self,
        id: NodeId,
        signature: Code,
        results: &Results,
    ) -> Result<Code> {
        self.validate_result_fields(id, results)?;
        self.meta = true;
        let mut fields = vec![];
        for (index, (name, _)) in results.fields.iter().enumerate() {
            let typ = Code::concat([
                self.g(format!("{}meta.type_proc_return_type(", self.prefix), id),
                signature.clone(),
                self.g(format!(",{index})"), id),
            ]);
            if results.fields.len() == 1 {
                return Ok(typ);
            }
            fields.extend([self.g(format!("{name}: "), id), typ, self.g(",", id)]);
        }
        Ok(Code::concat([
            self.g("struct {", id),
            Code::concat(fields),
            self.g("}", id),
        ]))
    }

    fn validate_result_fields(&self, id: NodeId, results: &Results) -> Result<()> {
        if results.fields.is_empty() {
            return Err(self.result_error(id,
                "result_type_of: the call has no return values and therefore no result type."));
        }
        if !resulttypes::unique_names(results) {
            return Err(self.result_error(id,"result_type_of: result field names collide. Name the results explicitly or supply an explicit result_type."));
        }
        Ok(())
    }

    pub(super) fn result_query(&mut self, id: NodeId) -> Result<Option<Code>> {
        let query = self.reference(id);
        if !resulttypes::is_query(self.resolver, query) {
            return Ok(None);
        }
        let Some(call) = resulttypes::expression(self.resolver, query) else {
            return Err(self.result_error(id,"result_type_of requires exactly one call expression, for example result_type_of(calculate(**Job{}))."));
        };
        let results = resulttypes::resolve(self.resolver, call, &Substitutions::new(), None);
        let Some(results) = results else {
            // With a single return slot in every overload, no field names
            // need synthesizing. Let the same native call resolve conversions,
            // callback signatures, omitted defaults and variadic arguments.
            let callee = self.role(call.node, "callee")?;
            let candidates = self.resolver.candidates(self.reference(callee));
            if candidates.len() > 1 && candidates.into_iter().all(|target| {
                let s = &self.resolver.sources[target.file];
                s.node(target.node).kind == "Procedure" && s.role(target.node,"type")
                    .is_some_and(|node| self.resolver.fields(Ref {node, ..target},"results").len() == 1)
            }) {
                let type_of = self.native("type_of");
                let value = self.query_value(call.node)?;
                return Ok(Some(Code::concat([self.g(format!("{type_of}("),id),value,self.g(")",id)])
                    .expansion(&self.source.path,self.source.node(id).span)));
            }
            return Err(self.result_error(id,"result_type_of cannot resolve the callback's result signature from these argument types."));
        };
        let callee = self.resolver.sources[call.file]
            .role(call.node, "callee")
            .map(|node| Ref {
                file: call.file,
                node,
            });
        let replacement = if let Some(callee) = callee {
            self.result_literal(callee)?
        } else {
            None
        };
        let saved = if let (Some(callee), Some(code)) = (callee, replacement) {
            Some((
                callee.node,
                self.switch_replacements.insert(callee.node, code),
            ))
        } else {
            None
        };
        self.querying += 1;
        let owner = &self.resolver.sources[call.file];
        let args = owner.group(call.node, "args");
        let empty_spread = args.len() == 1
            && owner.node(args[0]).kind == "Unary"
            && owner.node(args[0]).op == "**"
            && resulttypes::argument_types(self.resolver, call, &Substitutions::new()).is_empty();
        let call = if empty_spread {
            self.render(owner.role(call.node, "callee").unwrap(), None, false)
                .map(|code| Code::concat([code, self.g("()", id)]))
        } else {
            self.render(call.node, None, false)
        };
        self.querying -= 1;
        if let Some((node, old)) = saved {
            if let Some(old) = old {
                self.switch_replacements.insert(node, old);
            } else {
                self.switch_replacements.remove(&node);
            }
        }
        let call = call?;
        let code = if callee.is_some_and(|c| self.computed_callee(c.node)) {
            self.computed_result_type(id, call, &results)?
        } else {
            self.result_type_code(id, call, &results)?
        };
        let code = self.return_query_witness(id, code, &results);
        Ok(Some(
            code.expansion(&self.source.path, self.source.node(id).span),
        ))
    }

    // Odin checks a return annotation with new polymorphic parameters
    // disabled, even while resolving the callee's own generic declaration.
    // A fixed primitive return slot can be named directly. Keep the full
    // native witness in the same procedure, where the arguments are visible
    // and the callee can introduce its parameters. A disagreement is an error.
    fn return_query_witness(&mut self, id: NodeId, witness: Code, results: &Results) -> Code {
        let Some(sig) = self
            .source
            .ancestors(id)
            .take_while(|&p| self.source.node(p).kind != "Procedure")
            .find(|&p| self.source.node(p).kind == "ProcedureType")
        else {
            return witness;
        };
        let Some(body) = self
            .source
            .role(sig, "results")
            .filter(|&fields| {
                self.source
                    .node(fields)
                    .span
                    .contains(self.source.node(id).span)
            })
            .and_then(|_| self.source.node(sig).parent)
            .filter(|&proc| self.source.node(proc).kind == "Procedure")
            .and_then(|proc| self.source.role(proc, "body"))
        else {
            return witness;
        };
        let target = results.signature;
        let owner = &self.resolver.sources[target.file];
        if !owner
            .descendants(target.node)
            .any(|n| owner.node(n).kind == "PolyType")
        {
            return witness;
        }
        let fields = self.resolver.fields(target, "results");
        let [(_, Some(annotation))] = fields.as_slice() else {
            return witness;
        };
        let Some(Type::Scalar { name, .. } | Type::String { name, .. }) =
            self.resolver.primitive(*annotation)
        else {
            return witness;
        };
        let ty = self.native(&name);
        let check = Code::concat([
            self.g("\nwhen ", id), witness,
            self.g(format!(" != {ty} {{ #panic(\"result_type_of: generic result disagrees with its declared type\") }}\n"), id),
        ]);
        self.helpers.insert(
            (body, self.prefix.clone(), format!("return_query_{}", id.0)),
            check,
        );
        self.g(ty, id)
    }

    // Keep the complete call in an unevaluated type operand so Odin checks
    // its arguments even though neither the callback factory nor its arguments run.
    fn computed_result_type(&mut self, id: NodeId, call: Code, results: &Results) -> Result<Code> {
        self.validate_result_fields(id, results)?;
        let type_of = self.native("type_of");
        if results.fields.len() == 1 {
            return Ok(Code::concat([self.g(format!("{type_of}("), id), call, self.g(")", id)]));
        }
        // Odin expands multiple results in argument position. The named helper
        // supplies that context and infers the concrete type of every field.
        let name = format!("{}result_pack_{}", self.prefix, id.0);
        let mut parameters = Vec::new();
        let mut fields = Vec::new();
        for (index, (field, _)) in results.fields.iter().enumerate() {
            let typ = format!("{}T{index}", self.prefix);
            parameters.push(format!("_: ${typ}"));
            fields.push(format!("{field}: {typ}"));
        }
        let body = self.g(format!("\n{name} :: proc \"contextless\"({}) -> struct {{{}}} {{ return {{}} }}\n",
            parameters.join(", "), fields.join(", ")), id);
        self.helpers.insert((self.helper_scope(id), self.prefix.clone(), name.clone()), body);
        Ok(Code::concat([self.g(format!("{type_of}({name}("), id), call, self.g("))", id)]))
    }

    pub(super) fn result_query_field(&mut self, id: NodeId) -> Result<Option<Code>> {
        let Some(query) = self.source.role(id, "default") else {
            return Ok(None);
        };
        if !resulttypes::is_query(self.resolver, self.reference(query)) {
            return Ok(None);
        }
        let Some(name) = self.source.group(id, "names").first().copied() else {
            return Ok(None);
        };
        // A dependent type default is supplied at its callers, where the
        // callback's overload/generic specialization and result names are known.
        if !self
            .source
            .ancestors(id)
            .any(|node| self.source.node(node).kind == "ProcedureType")
        {
            return Ok(None);
        }
        let typ = self.source.role(id, "type");
        if !typ.is_some_and(|typ| self.source.node(typ).kind == "TypeidType") {
            return Err(self.result_error(id,"A result_type_of parameter default requires an explicit '$name: typeid' parameter."));
        }
        Ok(Some(Code::concat([
            self.render(name, None, false)?,
            self.g(": typeid", id),
        ])))
    }

    fn query_witness(
        &mut self,
        site: NodeId,
        signature: Ref,
        query: &resulttypes::DefaultQuery,
        parameters: &HashMap<String, Ref>,
        bindings: &Substitutions,
        literal: &Option<Code>,
        mapping: Option<(bool, usize)>,
    ) -> Result<Code> {
        if let Some((spread, arguments)) = mapping {
            let callback = parameters
                .get(&self.resolver.fields(signature, "params")[query.callback].0)
                .copied()
                .unwrap();
            let jobs = parameters.get("jobs").copied().unwrap();
            self.querying += 1;
            let callback_code = if let Some(code) = literal {
                Ok(code.clone())
            } else {
                self.render(callback.node, None, false)
            };
            let jobs_code = self.render(jobs.node, None, false);
            self.querying -= 1;
            let mut code = vec![callback_code?, self.g("(", site)];
            let literal_proc=Ref{node:if callback.file==self.file{self.unparen(callback.node)}else{callback.node},..callback};
            if literal.is_some() && self.borrowing.callbacks.contains(&literal_proc)
                && self.resolver.sources[literal_proc.file].node(literal_proc.node).data["pure"]!=true {
                // This witness inspects a signature only. The actual callback
                // below binds the caller's permissions, not this owned schema.
                let keys=self.borrowing.profiles.values().flatten()
                    .filter(|(access,_)|access.procedure==literal_proc)
                    .map(|(access,_)|format!("{}:[0]u8",access.key(self.resolver)))
                    .collect::<std::collections::BTreeSet<_>>();
                code.push(self.g(format!("struct{{{}}}{}",keys.into_iter().collect::<Vec<_>>().join(","),if !spread||arguments>0{","}else{""}),site));
            }
            if !spread || arguments > 0 {
                let type_of = self.native("type_of");
                let jobs_code = jobs_code?;
                if spread {
                    // Odin can select a one-argument overload before expanding
                    // `**`. Explicit field witnesses keep overload arity visible.
                    self.meta = true;
                    let typ = self.resolver.type_of(jobs);
                    let fields = self
                        .resolver
                        .record_fields(typ.element().unwrap_or(&Type::Unknown));
                    for (i, (name, _)) in fields.iter().enumerate() {
                        if i > 0 {
                            code.push(self.g(",", site));
                        }
                        code.extend([
                            self.g(
                                format!("{}meta.type_field_type({type_of}((", self.prefix),
                                site,
                            ),
                            jobs_code.clone(),
                            self.g(format!(")[0]),{}){{}}", serde_json::json!(name)), site),
                        ]);
                    }
                } else {
                    code.extend([
                        self.g(format!("{type_of}(("), site),
                        jobs_code,
                        self.g(")[0]){}", site),
                    ]);
                }
            }
            code.push(self.g(")", site));
            return Ok(Code::concat(code));
        }
        let owner = &self.resolver.sources[query.call.file];
        let span = owner.node(query.call.node).span;
        let args = owner.group(query.call.node, "args");
        if args.len() == 1
            && owner.node(args[0]).kind == "Unary"
            && owner.node(args[0]).op == "**"
            && resulttypes::argument_types(self.resolver, query.call, bindings).is_empty()
        {
            if let Some(callback) = parameters
                .get(&self.resolver.fields(signature, "params")[query.callback].0)
                .filter(|arg| arg.file == self.file)
            {
                return Ok(Code::concat([
                    if let Some(code) = literal {
                        code.clone()
                    } else {
                        self.render(callback.node, None, false)?
                    },
                    self.g("()", site),
                ]));
            }
        }
        let params = self.resolver.fields(signature, "params");
        let mut replacements = vec![];
        // A selector or named field is never a reference to a parameter,
        // even if it happens to have the same spelling.
        let referenced = |node: NodeId, name: &str| {
            owner.node(node).kind == "Ident" && owner.text(node) == name
                && !owner.node(node).parent.is_some_and(|p| owner.role(p,"field") == Some(node))
        };
        // Substitute types through native type_of witnesses. No job or argument
        // expression is evaluated by a type query, including empty job slices.
        for (name, annotation) in &params {
            let Some(argument) = parameters
                .get(name)
                .filter(|arg| arg.file == self.file)
                .copied()
            else {
                continue;
            };
            if let Some(annotation) = annotation {
                let source = &self.resolver.sources[annotation.file];
                let kind = source.node(annotation.node).kind.as_str();
                // In f(T{}), T belongs to the callee. Bind it using the
                // actual argument for x:$T or its element for xs:[]$T.
                // Keep the witness unevaluated, including for an empty slice.
                let shape = match kind {
                    "PolyType" => Some((annotation.node, ")")),
                    "ArrayType" if source.role(annotation.node, "len").is_none() => source
                        .role(annotation.node, "elem")
                        .filter(|elem| source.node(*elem).kind == "PolyType")
                        .map(|elem| (elem, ")[0]")),
                    _ => None,
                };
                if let Some((ty, suffix)) = shape {
                    let generic = source.text(ty).trim_start_matches('$').split('/').next().unwrap().trim();
                    let mut sites = owner.descendants(query.call.node)
                        .filter(|&node| referenced(node, generic)).peekable();
                    if sites.peek().is_some() {
                        let typeof_ = self.native("type_of");
                        self.querying += 1;
                        let actual = self.render(argument.node, None, false);
                        self.querying -= 1;
                        let code = Code::concat([
                            self.g(format!("{typeof_}(("), site), actual?,
                            self.g(format!("{suffix})"), site),
                        ]);
                        replacements.extend(sites.map(|node| (owner.node(node).span, code.clone())));
                    }
                }
            }
            for node in owner.descendants(query.call.node) {
                if referenced(node, name) {
                    replacements.push((
                        owner.node(node).span,
                        if name == &self.resolver.fields(signature, "params")[query.callback].0
                            && literal.is_some()
                        {
                            literal.clone().unwrap()
                        } else {
                            self.render(argument.node, None, false)?
                        },
                    ));
                }
            }
        }
        replacements.sort_by_key(|(span, _)| span.start);
        let mut cursor = span.start;
        let mut parts = vec![];
        for (at, code) in replacements {
            if at.start < cursor {
                continue;
            }
            parts.push(self.g(owner.slice(Span::new(cursor, at.start)), site));
            parts.push(code);
            cursor = at.end;
        }
        parts.push(self.g(owner.slice(Span::new(cursor, span.end)), site));
        Ok(Code::concat(parts))
    }

    pub(super) fn result_default_call(
        &mut self,
        id: NodeId,
        constant: bool,
    ) -> Result<Option<Code>> {
        let callee = self.role(id, "callee")?;
        let candidates = self.resolver.candidates(self.reference(callee));
        for candidate in candidates {
            let owner = &self.resolver.sources[candidate.file];
            let signature = if owner.node(candidate.node).kind == "Procedure" {
                Ref {
                    file: candidate.file,
                    node: owner.role(candidate.node, "type").unwrap_or(candidate.node),
                }
            } else {
                candidate
            };
            let queries = resulttypes::default_queries(self.resolver, signature);
            let Some(query) = queries.first() else {
                continue;
            };
            let Some((bindings, callback, parameters)) =
                resulttypes::bind_default(self.resolver, self.reference(id), signature, query, &Default::default())
            else {
                continue;
            };
            let (resolved, ambiguous) = resulttypes::resolve_default(
                self.resolver,
                self.reference(id),
                query.call,
                &bindings,
                callback,
            );
            let Some(results) = resolved else {
                let message = if ambiguous {
                    "Ambiguous pmap callback: both whole-element and argument-bundle overloads match. Select a specific callback."
                } else if !crate::parallelcompile::is_call(self.resolver, self.reference(id)) {
                    "Cannot resolve the mapping callback from the job field types. Job fields must match callback parameters in order."
                } else {
                    "Cannot resolve the mapping callback: a single-parameter callback receives the whole slice element; multiple or variadic parameters require matching struct job fields in order."
                };
                return Err(self.result_error(id, message));
            };
            let literal = self.result_literal(callback)?;
            let checked_literal=literal.is_some()
                && self.borrowing.callbacks.contains(&Ref{node:self.unparen(callback.node),..callback})
                && self.source.node(self.unparen(callback.node)).data["pure"]!=true;
            let witness = self.query_witness(
                id,
                signature,
                query,
                &parameters,
                &bindings,
                &literal,
                results
                    .spread
                    .map(|spread| (spread, results.arguments.len())),
            )?;
            let args = self.source.group(id, "args").to_vec();
            let names = self.resolver.fields(signature, "params");
            // The action overload omits the dependent result-type parameter.
            // Its third positional argument is workers, not result_type.
            let action = results.fields.is_empty()
                && crate::parallelcompile::is_call(self.resolver, self.reference(id));
            let query_position = names
                .iter()
                .position(|(name, _)| name == &query.name)
                .unwrap_or(names.len());
            let supplied = args.iter().enumerate().any(|(index, arg)| {
                if self.source.node(*arg).kind == "FieldValue" {
                    self.source
                        .role(*arg, "field")
                        .is_some_and(|field| self.source.text(field) == query.name)
                } else if !action {
                    names
                        .get(index)
                        .is_some_and(|(name, _)| name == &query.name)
                } else {
                    false
                }
            });
            if results.fields.is_empty() && supplied {
                return Err(self.result_error(
                    id,
                    "The callback has no return values; result_type cannot be supplied.",
                ));
            }
            if supplied && !results.fields.is_empty() {
                if let Some(argument) = parameters.get(&query.name) {
                    let explicit = self.resolver.type_of(*argument);
                    let fields = if results.fields.len() == 1 {
                        vec![(String::new(), explicit)]
                    } else {
                        self.resolver.record_fields(&explicit)
                    };
                    if fields.len() != results.fields.len() {
                        return Err(self.result_error(id,"result_type must match the callback's return count and field types, in order. Only field names may be overridden."));
                    }
                    if fields
                        .iter()
                        .zip(&results.fields)
                        .any(|((_, actual), (_, expected))| {
                            resulttypes::concrete(actual)
                                && resulttypes::concrete(expected)
                                && actual != expected
                        })
                    {
                        return Err(self.result_error(id,"result_type must match the callback's return count and field types, in order. Only field names may be overridden."));
                    }
                }
            }
            let callback_name = &names[query.callback].0;
            let callback_candidates = self.resolver.candidates(callback);
            let static_callback = results.spread.is_some()
                && crate::parallelcompile::known_callback(self.resolver, callback);
            let specialize = static_callback
                || self.checked_targets.contains_key(&id)
                    && crate::parallelcompile::is_call(self.resolver, self.reference(id))
                || callback_candidates.len() > 1
                || self.resolver.sources[results.signature.file]
                    .descendants(results.signature.node)
                    .any(|node| {
                        self.resolver.sources[results.signature.file]
                            .node(node)
                            .kind
                            == "PolyType"
                    })
                || callback_candidates.iter().any(|target| {
                    let source = &self.resolver.sources[target.file];
                    source
                        .descendants(target.node)
                        .any(|node| source.node(node).kind == "PolyType")
                });
            // Capture runtime arguments in their original order before arranging
            // the native call. Odin requires type parameters positionally; named
            // type arguments are otherwise ambiguous even on a direct call.
            let helper = format!("{}result_call_{}", self.prefix, id.0);
            let result_name = format!("{}Result", self.prefix);
            let mut helper_params = vec![];
            let mut call_args = vec![];
            let mut arranged = HashMap::new();
            let mut bound_values = HashMap::new();
            let mut explicit_type = None;
            let mut known_value = None;
            let owner = &self.resolver.sources[signature.file];
            let constant_parameters = owner
                .role(signature.node, "params")
                .into_iter()
                .flat_map(|list| &owner.node(list).children)
                .flat_map(|field| owner.group(*field, "names"))
                .filter(|name| owner.node(**name).kind == "PolyType")
                .map(|name| owner.text(*name).trim_start_matches('$').to_string())
                .collect::<HashSet<_>>();
            for (index, arg) in args.iter().enumerate() {
                let named = self.source.node(*arg).kind == "FieldValue";
                let name = if named {
                    self.source
                        .role(*arg, "field")
                        .map(|field| self.source.text(field).to_string())
                        .unwrap_or_default()
                } else {
                    names
                        .get(index + usize::from(action && index >= query_position))
                        .map(|(name, _)| name.clone())
                        .unwrap_or_default()
                };
                let value = if named {
                    self.role(*arg, "value")?
                } else {
                    *arg
                };
                if name == "__thor_pmap_spread" && results.spread.is_some() {
                    return Err(self.result_error(
                        *arg,
                        "pmap's argument mode is inferred and cannot be supplied explicitly.",
                    ));
                }
                if name == query.name {
                    explicit_type = Some(self.render(value, None, true)?);
                    continue;
                }
                let argument = if static_callback && name == *callback_name {
                    format!("{}known_callback_{}", self.prefix, id.0)
                } else {
                    format!("{}arg_{}", self.prefix, helper_params.len())
                };
                if name == *callback_name && specialize {
                    self.meta = true;
                    let callback_type = format!("{}Callback_{}", self.prefix, helper_params.len());
                    let signature = Code::concat([
                        self.g(format!("type_of({}meta.procedure_of(", self.prefix), id),
                        witness.clone(),
                        self.g("))", id),
                    ]);
                    if !static_callback {
                        helper_params.push(format!("${callback_type}: typeid"));
                        call_args.push(signature.clone());
                        helper_params.push(format!("{argument}: {callback_type}"));
                    }
                    bound_values.insert(
                        name.clone(),
                        Code::concat([self.g("cast(", id), signature, self.g(")nil", id)]),
                    );
                } else if constant_parameters.contains(&name) {
                    helper_params.push(format!(
                        "${argument}: ${}Arg_{}",
                        self.prefix,
                        helper_params.len()
                    ));
                    bound_values.insert(name.clone(), self.render(value, None, true)?);
                } else {
                    helper_params.push(format!(
                        "{argument}: ${}Arg_{}",
                        self.prefix,
                        helper_params.len()
                    ));
                }
                arranged.insert(name.clone(), argument.clone());
                let checked_callback = if literal.is_none()
                    && name == *callback_name
                    && crate::parallelcompile::is_call(self.resolver, self.reference(id))
                {
                    self.checked_targets
                        .get(&id)
                        .and_then(|targets| targets.first())
                        .copied()
                        .filter(|target| {
                            self.resolver.sources[target.file].node(target.node).data["pure"]
                                != true
                        })
                } else {
                    None
                };
                let value_code = if let Some(target) = checked_callback {
                    self.checked_callback_access(target, value)?
                } else if name == *callback_name && literal.is_some() {
                    literal.clone().unwrap()
                } else {
                    self.render(value, None, constant)?
                };
                if static_callback && name == *callback_name {
                    known_value = Some((value_code,checked_callback.is_some() || checked_literal));
                } else {
                    call_args.push(value_code);
                }
            }
            let callback_ownership=if known_value.as_ref().is_some_and(|(_,checked)|*checked) {
                let name=format!("{}CallbackOwnership_{}",self.prefix,id.0);
                helper_params.push(format!("${name}:typeid"));
                let fields=self.borrowing.profiles.get(&self.reference(id)).cloned().unwrap_or_default();
                let profile=self.ownership_profile_type(id,fields)?;
                call_args.push(profile);
                Some(name)
            }else{None};
            let mut native_args = vec![];
            let type_position = names
                .iter()
                .position(|(name, _)| name == &query.name)
                .unwrap_or(names.len());
            for (index, (name, _)) in names.iter().enumerate() {
                if name == "__thor_pmap_spread" && results.spread.is_some() {
                    continue;
                }
                if name == &query.name {
                    if !results.fields.is_empty() {
                        native_args.push(self.g(&result_name, id));
                    }
                } else if let Some(argument) = arranged.get(name) {
                    native_args.push(self.g(
                        if index < type_position {
                            argument.clone()
                        } else {
                            format!("{name}={argument}")
                        },
                        id,
                    ));
                }
            }
            if let Some(spread) = results.spread {
                native_args.push(self.g(format!("__thor_pmap_spread={spread}"), id));
            }
            if !results.fields.is_empty() {
                let typ = if let Some(explicit) = explicit_type {
                    explicit
                } else if results.spread.is_some() && !static_callback {
                    // A runtime factory is not a direct procedure for
                    // procedure_of(factory()(job)). Its procedure TYPE already
                    // contains all return types; querying it never runs it.
                    let callback_code = self.render(callback.node, None, false)?;
                    let type_of = self.native("type_of");
                    let signature = Code::concat([
                        self.g(format!("{type_of}("), id),
                        callback_code,
                        self.g(")", id),
                    ]);
                    self.result_signature_code(id, signature, &results)?
                } else {
                    self.result_type_code(id, witness, &results)?
                };
                helper_params.insert(0, format!("${result_name}: typeid"));
                call_args.insert(0, typ);
            }
            let target = if (static_callback || self.checked_targets.contains_key(&id))
                && crate::parallelcompile::is_call(self.resolver, self.reference(id))
            {
                let module = format!("{}checked_parallel", self.prefix);
                self.modules.insert(module.clone(), "thor:parallel".into());
                let entry = match (static_callback, self.checked_targets.contains_key(&id)) {
                    (true, true) => "_pmap_static_checked",
                    (true, false) => "_pmap_static",
                    (false, _) => "pmap_checked",
                };
                self.g(format!("{module}.{entry}"), id)
            } else {
                self.render(callee, None, constant)?
            };
            let mut native = vec![target, self.g("(", id)];
            for (index, arg) in native_args.into_iter().enumerate() {
                if index > 0 {
                    native.push(self.g(",", id));
                }
                native.push(arg);
            }
            for (_, code) in self.caller_arguments_for_signature(id, signature)? {
                native.push(code);
            }
            native.push(self.g(")", id));
            let native_call = Code::concat(native);
            let mut checks = vec![];
            if let Some((value,_)) = known_value {
                // Materialize the selected PROCEDURE, not merely a cast to its
                // type: Odin's typed constants can retain a partial generic
                // procedure when its result contains a dependent type.
                let jobs = &arranged["jobs"];
                let type_of = self.native("type_of");
                let job_type = format!("{type_of}(({jobs})[0])");
                let args = if results.spread == Some(false) {
                    format!("{job_type}{{}}")
                } else {
                    let typ = self.resolver.type_of(parameters["jobs"]);
                    self.resolver
                        .record_fields(typ.element().unwrap_or(&Type::Unknown))
                        .iter()
                        .map(|(name, _)| {
                            format!(
                                "{}meta.type_field_type({job_type},{}){{}}",
                                self.prefix,
                                json!(name)
                            )
                        })
                        .collect::<Vec<_>>()
                        .join(",")
                };
                let args=if let Some(profile)=callback_ownership {
                    format!("{profile}{}{args}",if args.is_empty(){""}else{","})
                }else{args};
                checks.push(Code::concat([
                    self.g(
                        format!(
                            "{} :: {}meta.procedure_of(",
                            arranged[callback_name], self.prefix
                        ),
                        id,
                    ),
                    value,
                    self.g(format!("({args}))\n"), id),
                ]));
            }
            let return_count = if results.fields.is_empty() {
                0
            } else {
                self.resolver.fields(signature, "results").len()
            };
            let mut returns = vec![];
            if return_count > 0 {
                self.meta = true;
                // Query the fully bound call at the original site. Doing this
                // in a generic helper's result annotation would expose the
                // callee's unbound native polymorphic parameters to Odin.
                let mut bound_args = vec![];
                for (index, (name, _)) in names.iter().enumerate() {
                    if name == "__thor_pmap_spread" && results.spread.is_some() {
                        continue;
                    }
                    let code = if name == &query.name {
                        Some(call_args[0].clone())
                    } else if let Some(value) = bound_values.get(name) {
                        Some(value.clone())
                    } else if let Some(argument) = arranged.get(name) {
                        let at = helper_params
                            .iter()
                            .position(|param| param.starts_with(&format!("{argument}:")))
                            .unwrap();
                        Some(call_args[at].clone())
                    } else {
                        None
                    };
                    if let Some(code) = code {
                        if !bound_args.is_empty() {
                            bound_args.push(self.g(",", id));
                        }
                        if index > type_position {
                            bound_args.push(self.g(format!("{name}="), id));
                        }
                        bound_args.push(code);
                    }
                }
                if let Some(spread) = results.spread {
                    if !bound_args.is_empty() {
                        bound_args.push(self.g(",", id));
                    }
                    bound_args.push(self.g(format!("__thor_pmap_spread={spread}"), id));
                }
                let bound_call = Code::concat([
                    self.render(callee, None, constant)?,
                    self.g("(", id),
                    Code::concat(bound_args),
                    self.g(")", id),
                ]);
                returns.push(self.g(" -> (", id));
                for index in 0..return_count {
                    if index > 0 {
                        returns.push(self.g(",", id));
                    }
                    let output = format!("{}Output_{index}", self.prefix);
                    helper_params.push(format!("${output}: typeid"));
                    call_args.push(Code::concat([
                        self.g(
                            format!(
                                "{}meta.type_proc_return_type(type_of({}meta.procedure_of(",
                                self.prefix, self.prefix
                            ),
                            id,
                        ),
                        bound_call.clone(),
                        self.g(format!(")),{index})"), id),
                    ]));
                    returns.push(self.g(output, id));
                }
                returns.push(self.g(")", id));
            }
            let declaration = Code::concat([
                self.g(
                    format!("\n{helper} :: proc({})", helper_params.join(",")),
                    id,
                ),
                Code::concat(returns),
                self.g(" {", id),
                Code::concat(checks),
                self.g(if return_count == 0 { "" } else { "return " }, id),
                native_call,
                self.g("}\n", id),
            ]);
            self.helpers.insert(
                (self.helper_scope(id), self.prefix.clone(), helper.clone()),
                declaration,
            );
            return Ok(Some(self.helper_call(id, &helper, call_args)));
        }
        Ok(None)
    }
}
