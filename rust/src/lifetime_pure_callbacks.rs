//! Checked pure callback effects and bounded owned-result shapes.
use super::*;

#[derive(Clone)]
pub(super) enum ResultShape {
    Inline,
    Buffer,
    Fields(Vec<(Key, Arc<ResultShape>)>),
}

impl Analysis<'_, '_> {
    /// A strict fn proof covers internal scratch storage. It says nothing about
    /// the lifetime of a reference supplied by the caller or an owned return.
    pub(super) fn checked_inline_call(
        &mut self,
        plan: &crate::semantics::CallPlan,
        inputs: &[Value],
    ) -> Option<Vec<Value>> {
        let instances = self.fn_proofs?.instances.get(&plan.procedure)?;
        if !instances.contains(&plan.bindings)
            || plan.arguments.len() != inputs.len()
            || plan.arguments.iter().any(|slot| slot.len() != 1)
        {
            return None;
        }
        let key = (plan.procedure, plan.bindings.clone());
        let count = if let Some(count) = self.summaries.checked_inline_results.get(&key) {
            *count
        } else {
            let count = self.inline_call_interface(plan);
            self.summaries.checked_inline_results.insert(key, count);
            count
        }?;
        // Address casts, file-status predicates and other tracked values can
        // carry provenance even through a nominally inline field.
        fn carries_provenance(v: &Value) -> bool {
            !v.refs.is_empty() || !v.procedures.is_empty() || v.allocator.is_some()
                || v.caller_tail || v.file_status.is_some() || !v.absent_when.is_empty()
                || v.nil_procedure || v.fields.values().any(carries_provenance)
        }
        if inputs.iter().any(carries_provenance) {
            return None;
        }
        crate::profile::count("lifetime.checked_inline_calls", 1);
        // No scalar value or branch outcome was established by this proof.
        Some(vec![Value { unknown: true, ..Value::default() }; count])
    }

    fn inline_call_interface(&mut self, plan: &crate::semantics::CallPlan) -> Option<usize> {
        let proc = plan.procedure;
        let source = &self.r.sources[proc.file];
        let decl = Ref { node: source.node(proc.node).parent?, ..proc };
        if source.node(proc.node).data["pure"] != true
            || source.node(plan.signature.node).data["diverging"] == true
            || self.r.attributes(decl).iter()
                .any(|(name, _)| name.starts_with("deferred_") || name == "disabled")
        {
            return None;
        }
        // Flatten grouped fields with the same arity the argument binder uses.
        for role in ["params", "results"] {
            if let Some(fields) = self.role(plan.signature, role) {
                for &node in &source.node(fields.node).children {
                    let field = Ref { node, ..fields };
                    if source.node(node).kind != "Field" || source.node(node).data["variadic"] == true
                        || source.node(node).data["by_ptr"] == true
                    {
                        return None;
                    }
                    let annotation = self.role(field, "type").or_else(|| self.role(field, "default"))?;
                    let typ = self.r.specialized_type(annotation, &plan.bindings);
                    if !self.inline_type(&typ, 0) {
                        return None;
                    }
                }
            }
        }
        Some(self.r.fields(plan.signature, "results").len())
    }

    fn callback_result_shape(
        &mut self,
        typ: &Type,
        active: &mut HashSet<Type>,
        depth: usize,
    ) -> Option<Arc<ResultShape>> {
        if let Some(shape) = self.summaries.callback_results.get(typ) {
            return shape.clone();
        }
        if depth > MAX_VALUE_DEPTH || !active.insert(typ.clone()) {
            return None;
        }
        let shape = if self.inline_type(typ, 0) || typ.pure_callable() {
            Some(ResultShape::Inline)
        } else {
            match base(typ) {
                Type::String { name, .. } if name == "string" => Some(ResultShape::Buffer),
                Type::Slice(elem) | Type::Dynamic(elem)
                    if self.inline_type(elem, 0) || elem.pure_callable() =>
                {
                    Some(ResultShape::Buffer)
                }
                Type::Struct(_) | Type::Record(..) | Type::Anonymous(_) => {
                    let fields = self.r.record_fields(typ);
                    if fields.len() > 64 {
                        None
                    } else {
                        fields
                            .into_iter()
                            .filter(|(name, _)| name != "_")
                            .map(|(name, typ)| {
                                self.callback_result_shape(&typ, active, depth + 1)
                                    .map(|shape| (Key::Field(name), shape))
                            })
                            .collect::<Option<Vec<_>>>()
                            .map(ResultShape::Fields)
                    }
                }
                Type::Array {
                    elem,
                    length: Some(length),
                } if (0..=16).contains(length) => self
                    .callback_result_shape(elem, active, depth + 1)
                    .map(|shape| {
                        ResultShape::Fields(
                            (0..*length)
                                .map(|index| (Key::Item(Some(index)), shape.clone()))
                                .collect(),
                        )
                    }),
                _ => None,
            }
        }
        .map(Arc::new);
        active.remove(typ);
        self.summaries
            .callback_results
            .insert(typ.clone(), shape.clone());
        shape
    }

    fn callback_result_value(
        &mut self,
        state: &mut State,
        f: &Frame,
        at: Ref,
        shape: &ResultShape,
    ) -> Value {
        if !self.budget(at) {
            return Value {
                unknown: true,
                ..Value::default()
            };
        }
        match shape {
            ResultShape::Inline => Value::default(),
            ResultShape::Buffer => {
                let mut value =
                    self.allocate(state, f, at, state.allocator.clone(), Value::default());
                // An opaque result can be nil/empty. Its potential allocation
                // still carries cleanup responsibility when it exists.
                for pointer in &value.refs {
                    state.cells.get_mut(&pointer.id).unwrap().life |= ABSENT;
                }
                value.may_nil = true;
                value
            }
            ResultShape::Fields(fields) => Value {
                fields: fields
                    .iter()
                    .map(|(key, shape)| {
                        (key.clone(), self.callback_result_value(state, f, at, shape))
                    })
                    .collect(),
                ..Value::default()
            },
        }
    }

    pub(super) fn pure_callback(
        &mut self,
        state: &mut State,
        f: &Frame,
        at: Ref,
        args: &[Ref],
        values: &[Value],
        callable_type: &Type,
    ) -> Option<Vec<Value>> {
        let Type::Function(signature, _) = base(callable_type) else {
            return None;
        };
        // Purity rules forbid retaining, modifying or releasing borrowed input.
        // Reading that input still requires its backing storage to be live.
        for (arg, value) in args.iter().zip(values) {
            let actual = self.role(*arg, "value").unwrap_or(*arg);
            let typ = self.typ(actual, f);
            self.fn_input(state, value, at);
            if Self::cstring_type(&typ) {
                self.check_termination(state, value, at);
            }
            if let Some(bytes) = value.bytes_len {
                self.memory_read(state, value, bytes, at);
            }
            if value.unknown
                && !value.caller_tail
                && !value.has_refs()
                && !self.inline_type(&typ, 0)
                && !typ.pure_callable()
            {
                self.report(
                    at,
                    None,
                    false,
                    "lifetime",
                    "pure callback input has unverified reference provenance",
                );
            }
        }
        let results = self.r.fields(*signature, "results");
        let mut output = Vec::with_capacity(results.len());
        for index in 0..results.len() {
            let typ = self
                .r
                .specialized_value_result(at, index, &f.bindings, &mut HashSet::new());
            let shape = self.callback_result_shape(&typ, &mut HashSet::new(), 0);
            if let Some(shape) = shape {
                output.push(self.callback_result_value(state, f, at, &shape));
            } else {
                self.report(
                    at,
                    None,
                    false,
                    "lifetime",
                    "pure callback result has an unsupported or unresolved ownership shape",
                );
                self.report(
                    at,
                    None,
                    false,
                    "leak",
                    "cleanup of this pure callback result cannot be verified from its type",
                );
                output.push(Value {
                    unknown: true,
                    ..Value::default()
                });
            }
        }
        crate::profile::count("lifetime.pure_callback_contracts", 1);
        Some(output)
    }
}
