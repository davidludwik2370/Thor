//! Reviewed checked scheduler boundary. Workers join before the input expires,
//! and checked pmap promotes live callback results into independently owned rows.
//! Mutation/release across jobs needs a separate disjointness proof.
use super::*;

impl Check<'_, '_> {
    pub(super) fn pmap_type(&mut self, at: Ref, frame: &Frame) -> Option<Type> {
        let callback = crate::parallelcompile::callback(self.r, at, &frame.bindings)?;
        if !callback.returns_values {
            return Some(Type::Unknown);
        }
        let args = self.group(at, "args");
        let explicit = args
            .iter()
            .find_map(|arg| {
                (self
                    .argument_name(*arg)
                    .is_some_and(|field| self.text(field) == "result_type"))
                .then(|| self.role(*arg, "value"))
                .flatten()
            })
            .or_else(|| {
                args.get(2)
                    .copied()
                    .filter(|arg| self.kind(*arg) != "FieldValue" && self.r.denotes_type(*arg))
            });
        let elem = if let Some(explicit) = explicit {
            self.r.specialized_type(explicit, &frame.bindings)
        } else {
            let signature = self.role(callback.procedure, "type")?;
            let fields = self
                .r
                .fields(signature, "results")
                .into_iter()
                .enumerate()
                .map(|(i, (name, typ))| {
                    let name = if name.is_empty() || name == "_" {
                        format!("v{i}")
                    } else {
                        name
                    };
                    (
                        name,
                        typ.map(|typ| self.r.specialized_type(typ, &callback.bindings))
                            .unwrap_or(Type::Unknown),
                    )
                })
                .collect::<Vec<_>>();
            if fields.len() == 1 {
                fields[0].1.clone()
            } else {
                Type::Anonymous(fields)
            }
        };
        Some(Type::Slice(Box::new(elem)))
    }

    pub(super) fn pmap_values(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        at: Ref,
        args: &[Ref],
        inputs: &[Value],
        depth: usize,
    ) -> Vec<Value> {
        let Some(callback) = crate::parallelcompile::callback(self.r, at, &frame.bindings) else {
            self.gap(at, "pmap callback has no resolved checked safety contract");
            return vec![Value {
                unknown: true,
                ..Value::default()
            }];
        };
        if crate::parallelcompile::explicit_allocator(self.r, at, callback.returns_values) {
            self.gap(
                at,
                "pmap custom allocators have no checked allocation contract",
            );
        }
        for (arg, input) in args.iter().zip(inputs) {
            if !self.r.denotes_type(*arg) && *arg != callback.argument {
                let snapshot = self.snapshot(state, input, at, &mut BTreeSet::new(), 0);
                self.valid(state, &snapshot, at, frame);
            }
        }
        let summary = self.procedure(
            callback.procedure,
            callback.bindings.clone(),
            EntryFacts::new(),
            depth + 1,
        );
        if !summary.complete {
            self.gap(at, "pmap callback has unresolved safety obligations");
        }
        let has_effects =
            !summary.writes.is_empty() || summary.input_life.values().any(|life| life & DEAD != 0);
        let needs_entries = !summary.pointer_preconditions.is_empty()
            || !summary.pointer_conditions.is_empty()
            || !summary.callback_conditions.is_empty()
            || !summary.invoked_callbacks.is_empty();
        if has_effects || needs_entries {
            if !self.pmap_job_effects(
                state,
                frame,
                at,
                args,
                inputs,
                &callback,
                has_effects,
                depth,
            ) {
                self.gap(at, "pmap needs individually verified jobs and disjoint mutable storage across jobs; borrowed storage cannot be released or mutated by workers");
            }
        }
        for default in callback.defaults {
            self.expr(state, frame, default, depth + 1);
        }
        if !callback.returns_values {
            return vec![];
        }
        let Some(typ) = self.pmap_type(at, frame) else {
            self.gap(at, "pmap result shape has no resolved safety contract");
            return vec![Value {
                unknown: true,
                ..Value::default()
            }];
        };
        self.checked_shape(&typ, at, 0);
        let mut result = self.owned_shape(state, &typ, at, 0, vec![], 0);
        if let Some(j) = self.jobs_argument(args) {
            result.length = inputs[j].length;
        }
        vec![result]
    }

    fn jobs_argument(&self, args: &[Ref]) -> Option<usize> {
        args.iter()
            .position(|arg| {
                self.argument_name(*arg)
                    .is_some_and(|f| self.text(f) == "jobs")
            })
            .or_else(|| args.iter().position(|arg| self.kind(*arg) != "FieldValue"))
    }

    /// Reuse the ordinary call transfer on exact job rows. For multiple writing
    /// jobs admit only scalar cells at distinct concrete local addresses: then
    /// every interleaving has the same lifetime effects as this traversal.
    fn pmap_job_effects(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        at: Ref,
        args: &[Ref],
        inputs: &[Value],
        callback: &crate::parallelcompile::Callback,
        writes: bool,
        depth: usize,
    ) -> bool {
        let Some(j) = self.jobs_argument(args) else {
            return false;
        };
        let jobs = &inputs[j];
        let Some(count) = jobs.length.filter(|n| *n <= 64) else {
            return false;
        };
        if jobs.refs.len() != 1 || !matches!(jobs.refs.first(), Some(Origin::Stack(_))) {
            return false;
        }
        let argument = self.argument_value(args[j]);
        let Some(elem) = self.typ(argument, frame).element().cloned() else {
            return false;
        };
        let Some(signature) = self.role(callback.procedure, "type") else {
            return false;
        };
        let spread = crate::resulttypes::signature_spreads(self.r, signature);
        let fields = if spread {
            self.r.record_fields(&elem)
        } else {
            vec![]
        };
        let params = self.r.fields(signature, "params");
        if params.len() != if spread { fields.len() } else { 1 }
            || params
                .iter()
                .any(|(_, t)| t.is_some_and(|t| self.kind(t) == "Ellipsis"))
        {
            return false;
        }
        let mut locations = BTreeSet::new();
        let mut buffers = BTreeSet::new();
        let mut rows = Vec::with_capacity(count);
        for i in 0..count {
            let cells = self.indexed(self.locations(jobs), &format!("[{i}]"));
            let row = self.load_memory(state, &cells, &elem, at);
            let values = if spread {
                let Some(values) = fields
                    .iter()
                    .map(|(n, _)| row.fields.get(n).cloned())
                    .collect::<Option<Vec<_>>>()
                else {
                    return false;
                };
                values
            } else {
                vec![row]
            };
            if writes && count > 1 {
                for (index, value) in values.iter().enumerate() {
                    let typ = if spread { &fields[index].1 } else { &elem };
                    match typ.storage_shape() {
                        Type::Scalar { .. } | Type::Enum(_) => {}
                        Type::Slice(inner)
                            if matches!(
                                inner.storage_shape(),
                                Type::Scalar { .. } | Type::Enum(_)
                            ) =>
                        {
                            let Some(owner @ Origin::Owned(..)) = value.refs.first() else {
                                return false;
                            };
                            if value.unknown
                                || value.view
                                || value.refs.len() != 1
                                || !value.fields.is_empty()
                                || !buffers.insert(owner.clone())
                            {
                                return false;
                            }
                        }
                        Type::Pointer(inner)
                            if matches!(
                                inner.storage_shape(),
                                Type::Scalar { .. } | Type::Enum(_)
                            ) =>
                        {
                            let places = self.locations(value);
                            if value.unknown || value.pointer != NON_NIL || places.len() != 1 {
                                return false;
                            }
                            let place = places.into_iter().next().unwrap();
                            if !matches!(place.owner, Origin::Stack(_))
                                || jobs.refs.contains(&place.owner)
                                || !matches!(place.path.as_slice(),[d] if d=="^")
                                    && !matches!(place.path.as_slice(),[d,k] if d=="^" && k.strip_prefix('[').and_then(|k|k.strip_suffix(']')).and_then(|n|n.parse::<usize>().ok()).is_some())
                                || !locations.insert(place)
                            {
                                return false;
                            }
                        }
                        _ => return false,
                    }
                }
            }
            rows.push(values);
        }
        // Slot zero is the scheduler's independently promoted result array.
        let mut next_slot = 1;
        for actuals in rows {
            if !self.step(at, frame, state, depth) {
                return false;
            }
            self.apply_callee(
                state,
                frame,
                at,
                callback.procedure,
                &callback.bindings,
                &actuals,
                depth,
                &mut next_slot,
                &mut Vec::new(),
            );
        }
        true
    }
}
