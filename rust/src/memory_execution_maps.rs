//! Map entries hold values. Copying a slice entry copies its allocation identity.
//! Taking the entry's address instead borrows the table and its current layout.
use super::*;

#[derive(Clone, Copy)]
enum KeyType {
    Integer,
    String,
}
#[derive(Clone, Debug, Ord, PartialOrd, Eq, PartialEq)]
enum Key {
    Integer(i32),
    String(String),
}

impl std::fmt::Display for Key {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Key::Integer(value) => write!(f, "{value}"),
            Key::String(value) => write!(f, "{value:?}"),
        }
    }
}

pub(super) struct Map {
    keys: KeyType,
    lazy_allocator: bool,
    zero: Value,
    entries: BTreeMap<Key, Value>,
    // After deleting a key, reinserting up to this many entries needs no growth.
    high_water: usize,
    first_store: Option<Ref>,
    generation: usize,
    released: bool,
    site: Ref,
}
pub(super) struct Slot {
    map: usize,
    key: Key,
    generation: usize,
}
#[derive(Default)]
pub(super) struct Maps {
    tables: Vec<Map>,
    slots: Vec<Slot>,
    stored_rows: BTreeMap<usize, Ref>,
}

impl Maps {
    pub(super) fn is_empty(&self) -> bool { self.tables.is_empty() }
    pub(super) fn len(&self, id: usize) -> i32 {
        self.tables[id].entries.len() as i32
    }
}
impl Execution<'_, '_> {
    pub(super) fn map_type(&mut self, mut ty: Ref, mut depth: usize) -> Option<Ref> {
        loop {
            if self.kind(ty) == "MapType" {
                return Some(ty);
            }
            ty = values::constant(self.r, ty)?;
            depth += 1;
            self.step(ty, depth).ok()?;
        }
    }

    pub(super) fn make_map(&mut self, site: Ref, ty: Ref, lazy_allocator: bool) -> Result<Value> {
        if self.arenas.ambient.is_some() || !self.s(ty).node(ty.node).op.is_empty() {
            return Err(self.gap(
                site,
                "This map needs a contract for its allocator, capacity or layout.",
            ));
        }
        let key = self.field(ty, "key")?;
        let keys = if self.r.native_builtin(key, "int") {
            KeyType::Integer
        } else if self.r.native_builtin(key, "string") {
            KeyType::String
        } else {
            return Err(self.gap(
                key,
                "Map keys need a verified equality and lifetime contract.",
            ));
        };
        let elem = self.field(ty, "value")?;
        let zero = if values::slice_rows(self.r, elem) == Some(values::Elements::Integers) {
            Value::EmptyRow
        } else if self.r.native_builtin(elem, "int") {
            Value::Int(0)
        } else {
            return Err(self.gap(
                elem,
                "This map value needs a verified copy and ownership contract.",
            ));
        };
        let id = self.maps.tables.len();
        self.maps.tables.push(Map {
            keys,
            lazy_allocator,
            zero,
            entries: BTreeMap::new(),
            high_water: 0,
            first_store: None,
            generation: 0,
            released: false,
            site,
        });
        self.record(
            site,
            format!("Create map {} with the default allocator.", id + 1),
        );
        Ok(Value::Map(id))
    }

    pub(super) fn map_binding(&self, at: Ref, frame: &Frame) -> Option<usize> {
        if self.maps.tables.is_empty() || self.kind(at) != "Ident" {
            return None;
        }
        match frame.get(self.text(at)) {
            Some(Value::Map(id)) => Some(*id),
            _ => None,
        }
    }
    pub(super) fn map_index(&self, at: Ref, frame: &Frame) -> Option<usize> {
        if self.kind(at) != "Index" {
            return None;
        }
        self.map_binding(self.role(at, "expr")?, frame)
    }
    fn map_address(&self, at: Ref, frame: &Frame) -> Option<usize> {
        if self.kind(at) != "Unary" || self.s(at).node(at.node).op != "&" {
            return None;
        }
        self.map_binding(self.role(at, "expr")?, frame)
    }
    fn table_live(&self, at: Ref, id: usize) -> Result<()> {
        let map = &self.maps.tables[id];
        if !map.released {
            return Ok(());
        }
        if map.entries.is_empty() {
            return Err(self.gap(at,"The map header still refers to released table storage. Access depends on the operation's empty-table path."));
        }
        Err(Stop::Violation(Event::at(
            self.r,
            at,
            format!("Map {} accesses its table after release.", id + 1),
        )))
    }

    // Key evaluation cannot mutate a table or free a sibling operand. Avoid
    // guessing either an unknown key or the order of effectful operands.
    fn map_key(&mut self, at: Ref, id: usize, frame: &Frame, depth: usize) -> Result<Key> {
        self.step(at, depth)?;
        match self.maps.tables[id].keys {
            KeyType::String => {
                let raw = self.text(at);
                if self.kind(at) == "Literal" && self.s(at).node(at.node).op == "string" {
                    if let Some(content) = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
                        if !content.contains('\\') {
                            return Ok(Key::String(content.into()));
                        }
                    }
                }
                Err(self.gap(at, "The string key needs a known value and live backing."))
            }
            KeyType::Integer => {
                if self.kind(at) == "Unary" && self.s(at).node(at.node).op == "-" {
                    let child = self.field(at, "expr")?;
                    if let Key::Integer(n) = self.map_key(child, id, frame, depth + 1)? {
                        if let Some(negative) = n.checked_neg() {
                            return Ok(Key::Integer(negative));
                        }
                    }
                }
                if self.inert_argument(at, frame) {
                    if let Value::Int(n) = self.expr(at, frame, depth + 1)? {
                        return Ok(Key::Integer(n));
                    }
                }
                Err(self.gap(at,"The map key is unresolved. Vet cannot determine which entry may be read, replaced or removed."))
            }
        }
    }

    // A copied header permits lookups only while the original table layout
    // stays stable. It conveys neither mutation rights nor ownership.
    pub(super) fn snapshot_map(&self, at: Ref, id: usize) -> Result<Value> {
        self.table_live(at, id)?;
        Ok(Value::MapRead(id, self.maps.tables[id].generation))
    }

    pub(super) fn snapshot_lookup(
        &mut self,
        at: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<Option<Value>> {
        let base = self.field(at, "expr")?;
        if self.kind(base) != "Ident" {
            return Ok(None);
        }
        let Some(&Value::MapRead(id, generation)) = frame.get(self.text(base)) else {
            return Ok(None);
        };
        if self.maps.tables[id].generation != generation {
            return Err(self.gap(
                at,
                "The map changed after the header copy. Look up the key through the current owner.",
            ));
        }
        self.map_lookup(at, id, frame, depth)
            .map(|(value, _)| Some(value))
    }

    pub(super) fn map_lookup(
        &mut self,
        at: Ref,
        id: usize,
        frame: &Frame,
        depth: usize,
    ) -> Result<(Value, bool)> {
        let key = self.map_key(self.field(at, "index")?, id, frame, depth + 1)?;
        self.table_live(at, id)?;
        let map = &self.maps.tables[id];
        Ok(match map.entries.get(&key) {
            Some(v) => (*v, true),
            None => (map.zero, false),
        })
    }

    pub(super) fn bind_map_results(
        &mut self,
        at: Ref,
        names: [Ref; 2],
        value: Ref,
        frame: &mut Frame,
        locals: &mut Vec<String>,
        depth: usize,
    ) -> Result<bool> {
        let pair = if let Some(id) = self.map_index(value, frame) {
            let (v, present) = self.map_lookup(value, id, frame, depth + 1)?;
            (v, Value::Bool(present))
        } else if self.kind(value) == "Call"
            && self
                .role(value, "callee")
                .is_some_and(|c| self.r.native_builtin(c, "delete_key"))
        {
            if self.read_only {
                return Err(self.gap(
                    value,
                    "Map removal mutates the table during argument evaluation.",
                ));
            }
            self.map_remove(value, &self.list(value, "args"), frame, depth + 1)?
        } else {
            return Ok(false);
        };
        let decl = self.s(at).node(at.node);
        if self.role(at, "type").is_some()
            || !(decl.mutable || decl.immutable)
            || !plain_local_attributes(self.s(at), at.node)
            || !crate::scoped::names(self.s(at), at.node).is_empty()
        {
            return Err(self.gap(
                at,
                "These map result bindings need a separate initialization or cleanup proof.",
            ));
        }
        for (n, v) in names.into_iter().zip([pair.0, pair.1]) {
            let name = self.text(n);
            if name == "_" {
                continue;
            }
            if self.kind(n) != "Ident" || frame.contains_key(name) {
                return Err(self.gap(n, "This map result requires a distinct local binding."));
            }
            locals.push(name.to_owned());
            frame.insert(name.to_owned(), v);
        }
        self.coverage.checked(value);
        Ok(true)
    }
    pub(super) fn map_contains(
        &mut self,
        at: Ref,
        id: usize,
        expr: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<Value> {
        let key = self.map_key(expr, id, frame, depth)?;
        self.table_live(at, id)?;
        let present = self.maps.tables[id].entries.contains_key(&key);
        Ok(Value::Bool(
            present == (self.s(at).node(at.node).op == "in"),
        ))
    }

    fn map_value_matches(&self, id: usize, value: Value) -> bool {
        match (self.maps.tables[id].zero, value) {
            (Value::Int(_), Value::Int(_) | Value::UnknownInt)
            | (Value::EmptyRow, Value::EmptyRow) => true,
            (Value::EmptyRow, Value::Slice { id: row, .. }) => {
                self.allocations[row].elements == values::Elements::Integers
            }
            _ => false,
        }
    }

    fn map_rhs(&mut self, rhs: Ref, id: usize, frame: &Frame, depth: usize) -> Result<Value> {
        // A direct read or a default-allocator make cannot replace the table
        // while a destination key or slot address is being evaluated.
        let mut value = rhs;
        let mut d = depth;
        loop {
            self.step(value, d)?;
            match self.kind(value) {
                "Literal" | "Ident" => break,
                "Index" if self.map_index(value, frame).is_some() => break,
                "Slice"
                    if ["low", "high"].iter().all(|k| {
                        self.role(value, k)
                            .is_none_or(|b| self.inert_argument(b, frame))
                    }) =>
                {
                    value = self.field(value, "expr")?
                }
                "Paren" => value = self.field(value, "expr")?,
                "Call"
                    if self
                        .role(value, "callee")
                        .is_some_and(|c| self.r.native_builtin(c, "make"))
                        && matches!(self.list(value,"args").as_slice(),[ty,n] if values::slice_rows(self.r,*ty)==Some(values::Elements::Integers) && self.inert_argument(*n,frame)) =>
                {
                    break
                }
                _ => {
                    return Err(self.gap(
                        rhs,
                        "This map store needs an evaluation-order proof for the value and table.",
                    ))
                }
            }
            d += 1;
        }
        let value = if self.r.native_builtin(rhs, "nil")
            && matches!(self.maps.tables[id].zero, Value::EmptyRow)
        {
            Value::EmptyRow
        } else {
            self.expr(rhs, frame, depth + 1)?
        };
        if !self.map_value_matches(id, value) {
            return Err(self.gap(rhs, "This value needs a separate map ownership contract."));
        }
        Ok(value)
    }

    pub(super) fn map_store(
        &mut self,
        at: Ref,
        idx: Ref,
        id: usize,
        rhs: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<()> {
        let key = self.map_key(self.field(idx, "index")?, id, frame, depth + 1)?;
        let val = self.map_rhs(rhs, id, frame, depth)?;
        self.table_live(at, id)?;
        if self.maps.tables[id].lazy_allocator && self.arenas.ambient.is_some() {
            return Err(self.gap(
                at,
                "This zero-initialized map may allocate with the selected arena.",
            ));
        }
        self.track_map_row(at, val);
        let map = &self.maps.tables[id];
        if !map.entries.contains_key(&key) {
            // Overapproximate possible growth. An insertion can fail and leave
            // the key absent. Failure alone cannot supply an unsafe witness.
            if map.entries.len() == map.high_water
                && !self.decisions.next().ok_or(Stop::Branch(at))?
            {
                self.feasibility_gap.get_or_insert_with(|| {
                    Event::at(
                        self.r,
                        at,
                        "This continuation requires map insertion to fail and return normally.",
                    )
                    .with_context(
                        self.r,
                        self.r.sources[at.file].text(at.node),
                        &self.calls,
                        self.detailed,
                    )
                });
                return Ok(());
            }
            self.maps.tables[id].generation += 1;
        }
        self.record(at, format!("Store a value at key {key} in map {}.", id + 1));
        let map = &mut self.maps.tables[id];
        map.first_store.get_or_insert(at);
        map.entries.insert(key, val);
        map.high_water = map.high_water.max(map.entries.len());
        self.coverage.checked(idx);
        Ok(())
    }

    pub(super) fn map_slot(
        &mut self,
        at: Ref,
        id: usize,
        frame: &Frame,
        depth: usize,
    ) -> Result<Value> {
        let key = self.map_key(self.field(at, "index")?, id, frame, depth + 1)?;
        self.table_live(at, id)?;
        if !self.maps.tables[id].entries.contains_key(&key) {
            return Ok(Value::Pointer(None));
        }
        let slot = self.maps.slots.len();
        self.maps.slots.push(Slot {
            map: id,
            key,
            generation: self.maps.tables[id].generation,
        });
        Ok(Value::MapSlot(slot))
    }
    pub(super) fn map_slot_binding(&self, at: Ref, frame: &Frame) -> Option<usize> {
        if self.maps.slots.is_empty() || self.kind(at) != "Deref" {
            return None;
        }
        let name = self.role(at, "expr")?;
        if self.kind(name) != "Ident" {
            return None;
        }
        match frame.get(self.text(name)) {
            Some(Value::MapSlot(slot)) => Some(*slot),
            _ => None,
        }
    }
    pub(super) fn map_write_slot(
        &mut self,
        at: Ref,
        slot: usize,
        rhs: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<()> {
        let id = self.maps.slots[slot].map;
        let val = self.map_rhs(rhs, id, frame, depth)?;
        self.read_slot(at, slot)?;
        self.track_map_row(at, val);
        let key = &self.maps.slots[slot].key;
        *self.maps.tables[id]
            .entries
            .get_mut(key)
            .expect("validated map slot") = val;
        Ok(())
    }
    pub(super) fn read_slot(&self, at: Ref, slot: usize) -> Result<Value> {
        let slot = &self.maps.slots[slot];
        let map = &self.maps.tables[slot.map];
        if map.released {
            return Err(Stop::Violation(Event::at(
                self.r,
                at,
                "The saved entry address points into a released map table.",
            )));
        }
        if map.generation == slot.generation {
            if let Some(v) = map.entries.get(&slot.key) {
                return Ok(*v);
            }
        }
        Err(self.gap(at,"The table changed after this entry address was taken. The address may have moved or its slot may have been reused. Look the key up again after the change and check that it is present."))
    }
    pub(super) fn release_map(&mut self, at: Ref, id: usize) -> Result<()> {
        let map = &mut self.maps.tables[id];
        if map.released {
            return Err(Stop::Violation(Event::at(
                self.r,
                at,
                "The map table is released a second time.",
            )));
        }
        if map.high_water > 0 {
            map.released = true;
        }
        self.record(
            at,
            format!(
                "Release the table of map {}. Its stored values receive shallow cleanup.",
                id + 1
            ),
        );
        Ok(())
    }

    pub(super) fn map_remove(
        &mut self,
        at: Ref,
        args: &[Ref],
        frame: &Frame,
        depth: usize,
    ) -> Result<(Value, Value)> {
        let [addr, expr] = args else {
            return Err(self.gap(at, "Map removal needs a table address and a key."));
        };
        let id = self
            .map_address(*addr, frame)
            .ok_or_else(|| self.gap(*addr, "Map removal requires a verified local table."))?;
        let key = self.map_key(*expr, id, frame, depth + 1)?;
        self.table_live(at, id)?;
        let map = &mut self.maps.tables[id];
        // This specific return has no fresh allocation. Stored row allocations
        // retain their own obligations even if the result is discarded.
        self.coverage.reclaimed.observe(at, true);
        let Some(val) = map.entries.remove(&key) else {
            return Ok((
                match map.keys {
                    KeyType::Integer => Value::Int(0),
                    KeyType::String => Value::Text,
                },
                map.zero,
            ));
        };
        map.generation += 1;
        let result = match &key {
            Key::Integer(n) => Value::Int(*n),
            Key::String(_) => Value::Text,
        };
        self.record(
            at,
            format!(
                "Remove key {key} from map {}. The copied value retains its backing storage.",
                id + 1
            ),
        );
        Ok((result, val))
    }
    pub(super) fn map_clear(&mut self, at: Ref, arg: Ref, frame: &Frame) -> Result<()> {
        let id = self
            .map_address(arg, frame)
            .ok_or_else(|| self.gap(arg, "Map clear requires a verified local table."))?;
        self.table_live(at, id)?;
        self.maps.tables[id].entries.clear();
        self.maps.tables[id].generation += 1;
        Ok(())
    }
    fn track_map_row(&mut self, store: Ref, value: Value) {
        if let Value::Slice { id, .. } = value {
            let alloc = &self.allocations[id];
            if !alloc.local && alloc.region.is_none() && alloc.len != 0 {
                self.maps.stored_rows.insert(id, store);
            }
        }
    }
    pub(super) fn finish_maps(&mut self) {
        // main has returned, all defers have run, and a write to untracked
        // storage would have stopped execution. Aliases to the same row count once.
        for (&id, &store) in &self.maps.stored_rows {
            let alloc = &self.allocations[id];
            if !alloc.freed {
                self.coverage.map_leak(
                    alloc.site,
                    store,
                    MapStorage::Row,
                    self.feasibility_gap.is_none(),
                );
            }
        }

        for map in &self.maps.tables {
            if let Some(store) = map.first_store.filter(|_| !map.released) {
                self.coverage.map_leak(
                    map.site,
                    store,
                    MapStorage::Table,
                    self.feasibility_gap.is_none(),
                );
            }
            self.coverage.reclaimed.observe(map.site, map.released || map.high_water == 0);
        }
    }
}
