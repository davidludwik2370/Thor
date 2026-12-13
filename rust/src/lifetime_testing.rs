//! The reviewed testing harness invokes the client, lends the tracker to
//! the verifier under its lock, then resets the tracking allocator.
use super::*;

const TRACKER_TAG: u8 = 11;

impl Analysis<'_, '_> {
    fn test_callback(&self, v: &Value, arity: usize) -> Option<Ref> {
        if v.unknown || v.may_nil || v.nil_procedure || v.procedures.len() != 1 {
            return None;
        }
        let proc = *v.procedures.first()?;
        let s = &self.r.sources[proc.file];
        let sig = self.role(proc, "type")?;
        if s.shared_native
            || self.role(proc, "body").is_none()
            || self.active.iter().any(|(p, _)| *p == proc)
            || self.r.fields(sig, "params").len() != arity
            || !self.r.fields(sig, "results").is_empty()
            || s.node(proc.node).parent.is_some_and(|n| {
                self.r
                    .attributes(Ref { node: n, ..proc })
                    .iter()
                    .any(|(k, _)| k.starts_with("deferred_") || k == "disabled")
            })
        {
            return None;
        }
        Some(proc)
    }

    // Observing lengths does not retain a pointer to the tracker or to
    // records owned by it. Other uses require a more specific contract.
    fn observes_tracker(&mut self, proc: Ref) -> Option<()> {
        let params = self.role(self.role(proc, "type")?, "params")?;
        let body = self.role(proc, "body")?;
        let s = &self.r.sources[proc.file];
        let tracker = s
            .node(params.node)
            .children
            .iter()
            .flat_map(|n| s.group(*n, "names"))
            .nth(1)?;
        let start = self.summaries.nodes;
        for node in s.descendants(body.node) {
            if !self.summaries.charge_node(start) {
                return None;
            }
            if s.node(node).kind == "Using" {
                return None;
            }
            if s.node(node).kind != "Ident" || s.text(node) != s.text(*tracker) {
                continue;
            }
            let sel = s.node(node).parent?;
            let call = s.node(sel).parent?;
            if self.symbol(Ref { node, ..proc })
                != Some(Ref {
                    node: *tracker,
                    ..proc
                })
                || s.node(sel).kind != "Selector"
                || s.role(sel, "expr") != Some(node)
                || !matches!(
                    s.text(s.role(sel, "field")?),
                    "allocation_map" | "bad_free_array"
                )
                || s.node(call).kind != "Call"
                || s.group(call, "args") != [sel]
                || !self.r.native_builtin(
                    Ref {
                        node: s.role(call, "callee")?,
                        ..proc
                    },
                    "len",
                )
            {
                return None;
            }
        }
        Some(())
    }

    pub(super) fn expect_leaks(
        &mut self,
        state: &mut State,
        f: &Frame,
        at: Ref,
        args: &[Ref],
        values: &[Value],
    ) -> Option<()> {
        self.ambient_effect = true;
        match self.r.build_define("ODIN_TEST_TRACK_MEMORY") {
            Some("false") => return Some(()),
            None | Some("true") => {}
            _ => return None,
        }
        let s = &self.r.sources[f.procedure.file];
        let decl = Ref {
            node: s.node(f.procedure.node).parent?,
            ..f.procedure
        };
        if self.active.len() >= MAX_DEPTH
            || self.async_callback
            || args.len() != 3
            || !self.r.attributes(decl).iter().any(|(k, _)| k == "test")
            || state.allocator != Allocator::Unknown
            || self.custom_formatting
        {
            return None;
        }
        let t = &values[self.argument(args, "t", 0)?];
        let client = self.test_callback(&values[self.argument(args, "client_test", 1)?], 1)?;
        let verifier = self.test_callback(&values[self.argument(args, "verifier", 2)?], 2)?;
        if !self.summaries.observers.contains(&verifier) {
            self.observes_tracker(verifier)?;
            self.summaries.observers.insert(verifier);
        }
        self.valid(state, t, at);
        for (index, proc) in [client, verifier].into_iter().enumerate() {
            let mut inputs = vec![t.clone()];
            let mut before = state.clone();
            if index == 1 {
                let tracker = self.object(
                    &mut before,
                    f.id,
                    at,
                    TRACKER_TAG,
                    Storage::Stack {
                        frame: f.id,
                        scope: f.scope,
                    },
                    Value::default(),
                );
                inputs.push(Value::reference(Place::root(tracker)));
            }
            self.active.push((proc, at));
            let exits = self.procedure(before, proc, inputs, Substitutions::new());
            self.active.pop();
            let mut after = None::<State>;
            for exit in exits.into_iter().filter(|e| e.control != Control::Stop) {
                if let Some(old) = &mut after {
                    old.merge(&exit.state);
                } else {
                    after = Some(exit.state);
                }
            }
            let Some(mut next) = after else {
                state.terminated = true;
                return Some(());
            };
            if index == 1 {
                if let Some(id) = self.ids.get(&(f.id, at, TRACKER_TAG)) {
                    next.cells.remove(id);
                }
            }
            *state = next;
        }
        // Only discharge a reset with no surviving heap owners. An unknown
        // allocator identity cannot establish which aliases free_all ends.
        let outstanding = state
            .cells
            .iter()
            .filter(|(id, c)| {
                c.life & LIVE != 0 && matches!(self.objects[**id].storage, Storage::Heap(_))
            })
            .map(|(id, _)| Value::reference(Place::root(*id)))
            .collect::<Vec<_>>();
        if !outstanding.is_empty() {
            self.unknown_call(
                state,
                at,
                &outstanding,
                "test allocator reset may invalidate surviving storage",
            );
        }
        crate::profile::count("lifetime.test_callbacks", 2);
        Some(())
    }
}
