//! A set owns its table only. Keys are shallow copies, including across a
//! clone and algebra operations. Keep those edges separate from table aliases.
use super::*;

impl Analysis<'_, '_> {
    // Match the automatic set temporaries in temporaries.rs. In particular a
    // call returning an owner (even sets.clone) is NOT a consumed literal.
    pub(super) fn consume_set_operand(&mut self, state: &mut State, mut at: Ref, value: &Value) {
        if !self.r.sources[at.file].thor || value.refs.len() != 1 || value.unknown {
            return;
        }
        while self.kind(at) == "Paren" {
            let Some(inner) = self.role(at, "expr") else {
                return;
            };
            at = inner;
        }
        if matches!(self.kind(at), "Compound" | "Binary")
            && self.objects[value.refs.first().unwrap().id].origin == at
        {
            self.release(state, value, at);
        }
    }

    pub(super) fn set_keys(&mut self, state: &State, table: &Value, at: Ref) -> Value {
        // Table access is certain. A lookup may never compare the bytes of
        // a particular retained key (e.g. a duplicate, removal or hash miss).
        self.direct(state, table, at);
        let mut keys = self.items(state, table, at);
        if keys.has_refs() {
            keys.invalidate();
            self.valid(state, &keys, at);
        }
        keys
    }

    fn set_result(&mut self, state: &mut State, f: &Frame, at: Ref, keys: Value) -> Value {
        let mut contents = Value::default();
        if keys.has_refs() || keys.unknown {
            contents.fields.insert(Key::Item(None), keys);
        }
        self.allocate(state, f, at, state.allocator.clone(), contents)
    }

    pub(super) fn clone_set(
        &mut self,
        state: &mut State,
        f: &Frame,
        at: Ref,
        src: &Value,
    ) -> Value {
        let keys = self.set_keys(state, src, at);
        self.set_result(state, f, at, keys)
    }

    pub(super) fn set_binary(
        &mut self,
        state: &mut State,
        f: &Frame,
        at: Ref,
        op: &str,
        lv: &Value,
        rv: &Value,
    ) -> Option<Value> {
        let left = self.role(at, "left")?;
        let right = self.role(at, "right")?;
        let lookup = matches!(op, "in" | "not_in");
        if !matches!(base(&self.typ(right, f)), Type::Set(_))
            || !lookup && !matches!(base(&self.typ(left, f)), Type::Set(_))
        {
            return None;
        }
        let right_keys = self.set_keys(state, rv, at);
        let mut result = Value::default();
        if lookup {
            self.valid(state, lv, left);
        } else {
            let mut keys = self.set_keys(state, lv, at);
            if !matches!(op, "==" | "!=") {
                // Intersection and difference always copy from the left.
                if matches!(op, "|" | "~") {
                    keys.merge(&right_keys);
                }
                result = self.set_result(state, f, at, keys);
            }
            self.consume_set_operand(state, left, lv);
        }
        self.consume_set_operand(state, right, rv);
        Some(result)
    }

    pub(super) fn clear_set(&mut self, state: &mut State, at: Ref, table: &Value) {
        self.direct(state, table, at);
        if !table.unknown && table.refs.len() == 1 {
            let p = table.refs.first().unwrap();
            if state.cells.get(&p.id).is_some_and(|cell| !cell.uncertain) {
                state.write(p, &Value::default(), false);
            }
        }
    }
}
