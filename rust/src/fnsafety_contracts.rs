//! Reviewed, bounded contracts for typed entries and compiler-owned results.
use super::*;

fn entry_path(path: &[String]) -> Vec<String> {
    path.iter()
        .map(|p| {
            if p.starts_with('[') {
                "[]".into()
            } else {
                p.clone()
            }
        })
        .collect()
}

pub(super) fn same_storage(a: &Origin, b: &Origin) -> bool {
    if a == b {
        return true;
    }
    match (a, b) {
        (Origin::Opaque(a, i, p), Origin::Opaque(b, j, q))
            if a == b && i == j && p.len() == q.len() =>
        {
            p.iter().zip(q).all(|(a, b)| {
                a == b || a == "[]" && b.starts_with('[') || b == "[]" && a.starts_with('[')
            })
        }
        _ => false,
    }
}

impl Check<'_, '_> {
    pub(super) fn contains_callback(&mut self, typ: &Type, depth: usize) -> bool {
        if depth > 24 {
            return true;
        }
        match typ.storage_shape() {
            Type::Function(..) | Type::Procedure(_) => true,
            Type::Array { elem, .. } | Type::Fixed { elem, .. } | Type::Vector { elem, .. } => {
                self.contains_callback(elem, depth + 1)
            }
            Type::Struct(_) | Type::Record(..) | Type::Anonymous(_) => self
                .r
                .record_fields(typ)
                .into_iter()
                .any(|(_, typ)| self.contains_callback(&typ, depth + 1)),
            Type::Union(..) => self
                .r
                .union_variants(typ)
                .iter()
                .any(|typ| self.contains_callback(typ, depth + 1)),
            _ => false,
        }
    }

    pub(super) fn projected_type(
        &mut self,
        state: &State,
        owner: &Origin,
        path: &[String],
    ) -> Type {
        let mut typ = state
            .opaque_types
            .get(owner)
            .cloned()
            .unwrap_or(Type::Unknown);
        for key in path {
            if key.starts_with('@') {
                continue;
            }
            typ = if key == "^" || key.starts_with('[') {
                typ.element().cloned().unwrap_or(Type::Unknown)
            } else {
                self.r
                    .record_fields(&typ)
                    .into_iter()
                    .find(|(n, _)| n == key)
                    .map(|(_, t)| t)
                    .unwrap_or(Type::Unknown)
            };
        }
        typ
    }
    pub(super) fn constant_size(&mut self, at: Ref, frame: &Frame) -> Option<usize> {
        let at = self.role(at, "value").unwrap_or(at);
        match self.r.constant_value(at, &frame.bindings, None) {
            Some(Constant::Integer(i)) => usize::try_from(i).ok(),
            _ => None,
        }
    }
    pub(super) fn grow(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        at: Ref,
        name: &str,
        args: &[Ref],
        inputs: &[Value],
    ) {
        let Some((arg, pointer)) = args.first().zip(inputs.first()) else {
            return;
        };
        let typ = self.typ(*arg, frame);
        let Type::Pointer(array) = typ.storage_shape() else {
            self.gap(at, "growth needs a tracked dynamic-array header pointer");
            return;
        };
        let Type::Dynamic(elem) = array.storage_shape() else {
            self.gap(at, "growth contract supports ordinary dynamic arrays only");
            return;
        };
        // Odin's ordinary dynamic-array growth operations explicitly accept a
        // nil header pointer. Its nil branch has no storage effects.
        frame.pointer_conditions.extend(
            pointer
                .refs
                .iter()
                .filter(|o| matches!(o, Origin::Input(..)))
                .cloned(),
        );
        if pointer.pointer == NIL {
            return;
        }
        let nil_state = (pointer.pointer & NIL != 0).then(|| state.clone());
        let mut checked_pointer = pointer.clone();
        checked_pointer.pointer = NON_NIL;
        checked_pointer.pointer_guarded = true;
        self.pointer_access(state, &checked_pointer, at, frame);
        let locations = self.locations(pointer);
        if locations.len() != 1 || locations.iter().any(|l| l.path.iter().any(|p| p == "[]")) {
            self.gap(at, "growth needs one stable header location");
            return;
        }
        let old = self.load_memory(state, &locations, array, at);
        self.valid_head(state, &old, at, frame);
        let length = old.length.or_else(|| old.refs.is_empty().then_some(0));
        let capacity = old.capacity.or_else(|| old.refs.is_empty().then_some(0));
        let amount = if name == "append" {
            if self.r.sources[at.file]
                .node(at.node)
                .spans
                .contains_key("ellipsis")
            {
                self.gap(at, "spread append needs a bounded element-copy contract");
                return;
            }
            Some(inputs.len().saturating_sub(1))
        } else {
            args.get(1).and_then(|arg| {
                let arg = self.role(*arg, "value").unwrap_or(*arg);
                match self.r.constant_value(arg, &frame.bindings, None) {
                    Some(Constant::Integer(n)) => usize::try_from(n.max(0)).ok(),
                    _ => None,
                }
            })
        };
        let required = if name == "append" {
            length.zip(amount).and_then(|(a, b)| a.checked_add(b))
        } else {
            amount
        };
        let stable = required.zip(capacity).is_some_and(|(n, cap)| n <= cap);
        let contents = self.snapshot(state, &old, at, &mut BTreeSet::new(), 0);
        let mut new = if stable {
            old.clone()
        } else {
            // The resize may move even when the allocator often grows in
            // place. Keep stale headers/views invalid on the relocation path.
            for owner in &old.refs {
                state.life.insert(owner.clone(), DEAD | LIVE);
            }
            let mut new = self.fresh(state, at, 0);
            self.initialize_heap(state, &mut new, array, Some(contents));
            new.capacity = required;
            new
        };
        if name == "append" {
            for (i, item) in inputs.iter().skip(1).enumerate() {
                self.valid(state, item, at, frame);
                let key = length
                    .and_then(|len| len.checked_add(i))
                    .map(|n| format!("[{n}]"))
                    .unwrap_or("[]".into());
                let cells = self.indexed(self.locations(&new), &key);
                let item = if matches!(elem.storage_shape(), Type::BigInteger | Type::BigRational) {
                    self.fresh(state, at, i + 1)
                } else {
                    item.clone()
                };
                self.store_memory(state, &cells, &item, at, key != "[]");
            }
            new.length = required;
        } else if name == "resize" {
            // Newly exposed cells are zeroed even after a shrink/regrowth.
            // An unknown boundary weakly joins zero with previous elements.
            let zero = self.zero(elem, 0);
            if let (Some(old_len), Some(new_len)) = (length, required) {
                if new_len > old_len && new_len - old_len <= MAX_FACTS {
                    for i in old_len..new_len {
                        let cells = self.indexed(self.locations(&new), &format!("[{i}]"));
                        self.store_memory(state, &cells, &zero, at, true);
                    }
                } else if new_len > old_len {
                    self.gap(at, "resize initialization exceeds the element budget");
                }
            } else {
                let cells = self.indexed(self.locations(&new), "[]");
                self.store_memory(state, &cells, &zero, at, false);
            }
            new.length = required;
        }
        if !stable {
            new.capacity = required;
        }
        self.store_memory(state, &locations, &new, at, true);
        if let Some(nil_state) = nil_state {
            state.join(&nil_state);
        }
        // Stack-backed headers also have an environment copy; reads prefer
        // their cell, so no caller or alias is silently retargeted.
    }

    pub(super) fn entry_flags(&self, index: usize, path: &[String]) -> Option<(u8, u8)> {
        self.entries
            .last()?
            .get(&Origin::Input(index, entry_path(path)))
            .copied()
    }

    pub(super) fn entry_facts(&mut self, state: &State, inputs: &[Value], at: Ref) -> EntryFacts {
        fn visit(
            state: &State,
            value: &Value,
            index: usize,
            path: Vec<String>,
            facts: &mut EntryFacts,
            seen: &mut BTreeSet<Location>,
            budget: &mut usize,
        ) {
            if *budget == 0 || path.len() > 24 {
                *budget = 0;
                return;
            }
            *budget -= 1;
            if value.callable != 0 || value.pointer != 0 {
                let flags = facts
                    .entry(Origin::Input(index, entry_path(&path)))
                    .or_default();
                flags.0 |= value.callable;
                flags.1 |= value.pointer;
            }
            for (name, field) in &value.fields {
                let mut path = path.clone();
                path.push(name.clone());
                visit(state, field, index, path, facts, seen, budget);
            }
            for location in &value.locations {
                if !seen.insert(location.clone()) {
                    *budget = 0;
                    continue;
                }
                for (cell, item) in &state.heap {
                    if cell.owner != location.owner || !cell.path.starts_with(&location.path) {
                        continue;
                    }
                    let mut next = path.clone();
                    if location.path.last().is_some_and(|p| p == "^") {
                        next.push("^".into());
                    }
                    next.extend_from_slice(&cell.path[location.path.len()..]);
                    visit(state, item, index, next, facts, seen, budget);
                }
                seen.remove(location);
            }
        }
        let mut facts = EntryFacts::new();
        let mut budget = MAX_FACTS;
        for (i, input) in inputs.iter().enumerate() {
            visit(
                state,
                input,
                i,
                vec![],
                &mut facts,
                &mut BTreeSet::new(),
                &mut budget,
            );
        }
        if budget == 0 {
            self.gap(
                at,
                "nullable entry graph requires a deeper or cyclic nullability summary",
            );
        }
        // Only departures from the valid, non-null formal entry need another
        // cache key. Exact element paths share a conservative wildcard entry.
        facts.retain(|_, (c, p)| *c & NIL != 0 || *p & NIL != 0);
        facts
    }

    pub(super) fn owned_shape(
        &mut self,
        state: &mut State,
        typ: &Type,
        at: Ref,
        slot: usize,
        path: Vec<String>,
        depth: usize,
    ) -> Value {
        if depth > 24 || state.life.len() + state.heap.len() + state.opaque_types.len() > MAX_FACTS
        {
            self.gap(
                at,
                "opaque result ownership shape exceeds the bounded type/fact budget",
            );
            return Value {
                unknown: true,
                ..Value::default()
            };
        }
        match typ.storage_shape() {
            Type::Function(..) => Value {
                callable: NIL | NON_NIL,
                ..Value::default()
            },
            Type::Array { .. } | Type::Fixed { .. } | Type::Vector { .. } => {
                state
                    .opaque_types
                    .insert(Origin::Opaque(at, slot, path.clone()), typ.clone());
                Value {
                    opaque: Some((at, slot, path)),
                    ..Value::default()
                }
            }
            Type::Struct(_) | Type::Record(..) | Type::Anonymous(_) => {
                let mut value = Value::default();
                for (name, typ) in self.r.record_fields(typ) {
                    if name == "_" {
                        continue;
                    }
                    let mut path = path.clone();
                    path.push(name.clone());
                    value.fields.insert(
                        name,
                        self.owned_shape(state, &typ, at, slot, path, depth + 1),
                    );
                }
                value
            }
            Type::Union(..) => {
                let mut value = self.zero(typ, 0);
                for typ in self.r.union_variants(typ) {
                    let name = variant_key(&typ);
                    let mut path = path.clone();
                    path.push(name.clone());
                    value.fields.insert(
                        name,
                        self.owned_shape(state, &typ, at, slot, path, depth + 1),
                    );
                }
                value
            }
            Type::Slice(_)
            | Type::Dynamic(_)
            | Type::String { .. }
            | Type::BigInteger
            | Type::BigRational => {
                let origin = Origin::Opaque(at, slot, path);
                state.opaque_types.insert(origin.clone(), typ.clone());
                state.life.entry(origin.clone()).or_insert(LIVE);
                Value {
                    refs: BTreeSet::from([origin.clone()]),
                    locations: BTreeSet::from([Location {
                        owner: origin,
                        path: vec![],
                    }]),
                    ..Value::default()
                }
            }
            _ if self.reference_type(typ, 0) => {
                self.gap(
                    at,
                    "opaque result has no supported public fn ownership shape",
                );
                Value {
                    unknown: true,
                    ..Value::default()
                }
            }
            _ => Value::default(),
        }
    }
}
