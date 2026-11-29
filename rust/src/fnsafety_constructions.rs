//! Compiler-owned formatting and sequence construction, with source-order
//! effects and the same temporary boundary used by native lowering.
use super::*;

impl Check<'_, '_> {
    pub(super) fn interpolation_value(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        at: Ref,
        depth: usize,
    ) -> Value {
        let parts = self.r.sources[at.file].node(at.node).data["parts"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        let mut args = self.group(at, "args").into_iter();
        for part in parts {
            if part["literal"] == true {
                continue;
            }
            let Some(field) = args.next() else {
                self.gap(at, "interpolation field metadata is unavailable");
                break;
            };
            let mut value = self.expr(state, frame, field, depth + 1);
            let typ = self.typ(field, frame);
            self.checked_shape(&typ, field, 0);
            let widths = part["format_exprs"].as_array().map_or(0, Vec::len);
            if widths != 0 && matches!(typ.storage_shape(), Type::BigInteger | Type::BigRational) {
                // Lowering snapshots borrowed managed scalars before a width
                // expression can replace/release their old numeric payload.
                self.valid(state, &value, field, frame);
                value = self.fresh(state, field, 1);
            }
            for _ in 0..widths {
                let Some(width) = args.next() else {
                    self.gap(at, "interpolation width metadata is unavailable");
                    break;
                };
                let width_value = self.expr(state, frame, width, depth + 1);
                self.valid(state, &width_value, width, frame);
            }
            let contents = self.snapshot(state, &value, field, &mut BTreeSet::new(), 0);
            self.valid(state, &contents, field, frame);
        }
        if args.next().is_some() {
            self.gap(at, "interpolation evaluation order is unavailable");
        }
        let value = self.fresh(state, at, 0);
        if let Some(root) = crate::lower::temporary_fstring_root(self.r, at) {
            state
                .temporaries
                .entry(Ref { node: root, ..at })
                .or_default()
                .extend(value.refs.iter().cloned());
        }
        value
    }

    pub(super) fn comprehension_value(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        at: Ref,
        depth: usize,
    ) -> Value {
        let typ = self.typ(at, frame);
        self.checked_shape(&typ, at, 0);
        if !matches!(typ.storage_shape(), Type::Slice(_) | Type::Dynamic(_)) {
            self.gap(
                at,
                "this comprehension container has no checked construction contract",
            );
            return Value {
                unknown: true,
                ..Value::default()
            };
        }
        if self.r.sources[at.file].node(at.node).data["spread"] == true {
            self.gap(
                at,
                "spread comprehension needs an element-copy ownership contract",
            );
            return Value {
                unknown: true,
                ..Value::default()
            };
        }
        let Some(loop_) = self.role(at, "loop") else {
            self.gap(at, "comprehension loop metadata is unavailable");
            return Value::default();
        };
        let mut result = self.fresh(state, at, 0);
        self.initialize_heap(state, &mut result, &typ, None);
        state.collections.insert(at, result.clone());
        let exits = self.statement(state.clone(), frame, loop_, false, depth + 1);
        let mut next = exits.into_iter().filter(|e| e.control == Control::Next);
        if let Some(first) = next.next() {
            *state = first.state;
            for exit in next {
                state.join(&exit.state);
            }
        } else {
            state.stopped = true;
        }
        state.collections.remove(&at);
        result
    }

    pub(super) fn comprehension_item(
        &mut self,
        mut state: State,
        frame: &mut Frame,
        at: Ref,
        depth: usize,
    ) -> Vec<Exit> {
        let mut exits = vec![];
        if let Some(condition) = self.role(at, "cond") {
            self.expr(&mut state, frame, condition, depth + 1);
            let selected = self.r.context_condition(condition, &frame.bindings);
            if selected != Some(true) {
                let mut no = state.clone();
                if self.refine(&mut no, condition, false, frame) {
                    exits.push(Exit {
                        state: no,
                        control: Control::Next,
                        values: vec![],
                        at,
                    });
                }
            }
            if selected == Some(false) || !self.refine(&mut state, condition, true, frame) {
                return exits;
            }
        }
        if let Some(output) = self.role(at, "output") {
            let mut item = self.expr(&mut state, frame, output, depth + 1);
            let typ = self.typ(output, frame);
            if matches!(typ.storage_shape(), Type::BigInteger | Type::BigRational) {
                self.valid(&state, &item, output, frame);
                item = self.fresh(&mut state, output, 1);
            }
            if let Some(buffer) = state.collections.get(&at).cloned() {
                let locations = self.indexed(self.locations(&buffer), "[]");
                self.store_memory(&mut state, frame, &locations, &item, output, false);
            } else {
                self.gap(at, "comprehension construction state is unavailable");
            }
        }
        exits.push(Exit {
            state,
            control: Control::Next,
            values: vec![],
            at,
        });
        flow::joined(exits)
    }
}
