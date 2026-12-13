//! A direct recursive call can preserve the caller graph while changing
//! inline counters and permutations. Propose that invariant only in the
//! symbolic root walk. Publish it after checking every exit and cleanup.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Input {
    Value,
    Inline(Ref),
    Forwarded(Ref),
}

impl Analysis<'_, '_> {
    fn parameter_names(&self, proc: Ref) -> Option<Vec<Ref>> {
        let params = self.role(self.role(proc, "type")?, "params")?;
        let mut names = vec![];
        for node in &self.r.sources[params.file].node(params.node).children {
            let field = Ref {
                node: *node,
                ..params
            };
            let data = &self.r.sources[field.file].node(field.node).data;
            if data["variadic"] == true
                || data["by_ptr"] == true
                || !self.group(field, "attributes").is_empty()
            {
                return None;
            }
            names.extend(self.group(field, "names"));
        }
        Some(names)
    }

    // Follow only whole arguments by resolved identity. Taking a field, storing,
    // converting, returning or passing to a runtime target is outside this proof.
    fn forwarded_borrow(&mut self, proc: Ref, name: Ref, start: usize) -> Option<()> {
        let mut pending = vec![(proc, name)];
        let mut visited = HashSet::new();
        while let Some((proc, name)) = pending.pop() {
            if !visited.insert((proc, name)) {
                continue;
            }
            if visited.len() > MAX_CALLS {
                return None;
            }
            let body = self.role(proc, "body")?;
            let s = &self.r.sources[proc.file];
            for node in s.descendants(body.node) {
                if !self.summaries.charge_node(start) {
                    return None;
                }
                if s.node(node).kind == "Using" {
                    return None;
                }
                let at = Ref { node, ..proc };
                if s.node(node).kind != "Ident"
                    || s.text(node) != self.text(name)
                    || self.symbol(at) != Some(name)
                {
                    continue;
                }
                let call = Ref {
                    node: s.node(node).parent?,
                    ..proc
                };
                if self.kind(call) != "Call" {
                    return None;
                }
                let callee = self.role(call, "callee")?;
                if !crate::parallelcompile::known_callback(self.r, callee) {
                    return None;
                }
                if s.group(call.node, "args").first() == Some(&node)
                    && !self.custom_formatting
                    && matches!(
                        self.r.library_member(callee, "core:testing").as_deref(),
                        Some("expect" | "expectf" | "expect_value")
                    )
                    && crate::privileges::verified_library(self.r, callee, "core:testing")
                {
                    continue;
                }
                let plans = self.r.call_plans(call, &Substitutions::new());
                let [plan] = plans.as_slice() else {
                    return None;
                };
                if self.r.sources[plan.procedure.file].shared_native || !plan.bindings.is_empty() {
                    return None;
                }
                let index = plan.arguments.iter().position(|xs| xs.as_slice() == [at])?;
                pending.push((
                    plan.procedure,
                    *self.parameter_names(plan.procedure)?.get(index)?,
                ));
            }
        }
        Some(())
    }

    fn induction_shape(&mut self, proc: Ref) -> Option<Vec<Input>> {
        let sig = self.role(proc, "type")?;
        let s = &self.r.sources[proc.file];
        let decl = Ref {
            node: s.node(proc.node).parent?,
            ..proc
        };
        if s.node(decl.node).kind != "Declaration"
            || !self.r.attributes(decl).is_empty()
            || s.node(proc.node).data["pure"] == true
            || !self.r.fields(sig, "results").is_empty()
        {
            return None;
        }
        let names = self.parameter_names(proc)?;
        let types = self.r.fields(sig, "params");
        if names.len() != types.len() {
            return None;
        }
        let start = self.summaries.nodes;
        let mut shape = vec![];
        for (name, (_, ty)) in names.into_iter().zip(types) {
            let t = self.r.type_of(ty?);
            shape.push(if self.inline_type(&t, 0) {
                Input::Value
            } else if let Type::Pointer(inner) = base(&t) {
                if self.inline_type(inner, 0) {
                    Input::Inline(name)
                } else {
                    self.forwarded_borrow(proc, name, start)?;
                    Input::Forwarded(name)
                }
            } else {
                return None;
            });
        }
        Some(shape)
    }

    // A scalar join may lose a counter's value without losing the object's
    // lifetime. A new reference (including an address cast to an integer)
    // or an opaque effect is a change to the graph and fails the proof.
    pub(super) fn induction_export(&self, id: Id, cell: &Cell, key: Ref) -> bool {
        let Some(Some(shape)) = self.summaries.induction_shapes.get(&key) else {
            return false;
        };
        if shape
            .iter()
            .any(|r| matches!(r,Input::Inline(name) if *name==self.objects[id].origin))
        {
            return Self::untracked(&cell.value);
        }
        !cell.uncertain
    }

    pub(super) fn induction_step(
        &mut self,
        state: &mut State,
        f: &Frame,
        at: Ref,
        plans: &[crate::semantics::CallPlan],
        evaluated: &HashMap<Ref, Value>,
    ) -> bool {
        let [plan] = plans else {
            return false;
        };
        let proc = plan.procedure;
        if proc != f.procedure
            || !plan.bindings.is_empty()
            || !f.bindings.is_empty()
            || self.async_callback
        {
            return false;
        }
        let root = f.id == 1 && self.active.is_empty();
        if !root && !self.summaries.inductive.contains(&proc) {
            return false;
        }
        if !self.summaries.induction_shapes.contains_key(&proc) {
            let proof = self.induction_shape(proc);
            self.summaries.induction_shapes.insert(proc, proof);
        }
        let Some(Some(shape)) = self.summaries.induction_shapes.get(&proc) else {
            return false;
        };
        if plan.arguments.len() != shape.len() {
            return false;
        }
        let mut pointers = vec![];
        for (arg, role) in plan.arguments.iter().zip(shape) {
            let [arg] = arg.as_slice() else {
                return false;
            };
            let Some(v) = evaluated.get(arg) else {
                return false;
            };
            let name = match role {
                Input::Value => {
                    if !Self::untracked(v) {
                        return false;
                    }
                    continue;
                }
                Input::Inline(n) | Input::Forwarded(n) => *n,
            };
            if self.symbol(*arg) != Some(name)
                || self.kind(*arg) != "Ident"
                || v.unknown
                || v.may_nil
                || v.refs.len() != 1
                || self.raw_summary_input(state, v)
            {
                return false;
            }
            let p = v.refs.first().unwrap();
            if !state.cells.get(&p.id).is_some_and(|c| {
                c.life == LIVE && (!c.uncertain || matches!(role, Input::Inline(_)))
            }) || root
                && (!matches!(self.objects[p.id].storage, Storage::Caller)
                    || self.objects[p.id].origin != name)
                || matches!(role, Input::Inline(_)) && !Self::untracked(&state.read(p))
            {
                return false;
            }
            pointers.push((v, matches!(role, Input::Inline(_))));
        }
        if pointers.is_empty() {
            return false;
        }
        if root {
            self.induction.get_or_insert(at);
        }
        for (v, write) in pointers {
            self.valid(state, v, at);
            if write {
                Self::forget_buffer_contents(state, v);
                for p in &v.refs {
                    if let Some(cell) = state.cells.get_mut(&p.id) {
                        cell.value.forget_scalar_facts();
                    }
                }
            }
        }
        crate::profile::count("lifetime.induction_steps", 1);
        true
    }
}
