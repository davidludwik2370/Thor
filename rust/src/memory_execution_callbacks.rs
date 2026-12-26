//! Fixed arrays copy their procedure values. Each indirect call still uses the
//! ordinary procedure interpreter and the current execution's storage.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Target {
    Body(Ref),
    Nil,
    Unknown(Ref),
}

#[derive(Default)]
pub(super) struct Callbacks {
    tables: Vec<Box<[Target]>>,
    integers: Vec<Option<i32>>,
    constants: HashMap<Ref, usize>,
    distinct_slots: HashMap<usize, Vec<usize>>,
}

impl Callbacks {
    pub(super) fn table_len(&self, id: usize) -> usize {
        self.tables[id].len()
    }
}

impl Execution<'_, '_> {
    pub(super) fn callback_type(&mut self, ty: Ref, depth: usize) -> Result<bool> {
        Ok(matches!(
            values::callback_shape(self.r, ty, depth, |a, d| self.step(a, d))?,
            Some((_, None))
        ))
    }

    pub(super) fn named_callback(
        &mut self,
        mut name: Ref,
        mut depth: usize,
    ) -> Result<Option<Ref>> {
        while super::super::direct_name(self.r, name) {
            let Some(id) = self.r.symbol(name) else { break };
            let sym = &self.r.symbols[id];
            if !sym.constant || sym.immutable || sym.parameter || sym.result {
                break;
            }
            if let Some(&body) = self.procedures.get(&sym.reference) {
                return Ok(Some(body));
            }
            let Some(value) = sym.value else { break };
            let s = &self.r.sources[sym.reference.file];
            if s.node(value).kind == "Procedure"
                && s.group(sym.reference.node, "attributes").is_empty()
                && s.ancestors(sym.reference.node)
                    .find(|n| s.node(*n).kind == "Procedure")
                    .is_some_and(|node| {
                        self.calls.contains(&Ref {
                            node,
                            ..sym.reference
                        })
                    })
            {
                return Ok(Some(Ref {
                    node: value,
                    ..sym.reference
                }));
            }
            self.step(name, depth)?;
            name = Ref {
                node: value,
                ..sym.reference
            };
            depth += 1;
        }
        Ok(None)
    }

    pub(super) fn callback_value(
        &mut self,
        at: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<Target> {
        if self.kind(at) == "Procedure" && self.role(at, "body").is_some() {
            return Ok(Target::Body(at));
        }
        if self.kind(at) == "Index" {
            if let Some(id) = self.table_source(self.field(at, "expr")?, frame, depth + 1)? {
                let i = self.table_index(at, id, frame, true, depth + 1)?;
                self.coverage.checked(at);
                return Ok(self.callbacks.tables[id][i]);
            }
        }
        if self.r.native_builtin(at, "nil") {
            return Ok(Target::Nil);
        }
        if self.kind(at) == "Selector" && self.graph_operand(at, frame, depth + 1)? {
            let (id, name) = self.record_place(at, frame, depth + 1)?;
            if let Value::Callback(t) = self.read_record(id, &name) {
                return Ok(t);
            }
            return Err(self.gap(at, "The selected field needs a callback value."));
        }
        if self.kind(at) == "Ident" {
            if let Some(value) = frame
                .get(self.text(at))
                .filter(|v| !matches!(v, Value::Declaration))
            {
                return match value {
                    Value::Callback(target) => Ok(*target),
                    Value::Pointer(None) => Ok(Target::Nil),
                    _ => Err(self.gap(at, "The callback value has no verified target.")),
                };
            }
        }
        if let Some(body) = self.named_callback(at, depth)? {
            return Ok(Target::Body(body));
        }
        if super::super::direct_name(self.r, at) {
            if let Some(i) = self.r.symbol(at) {
                let sym = &self.r.symbols[i];
                if let Some(node) = sym.annotation {
                    if self.callback_type(
                        Ref {
                            node,
                            ..sym.reference
                        },
                        depth + 1,
                    )? {
                        return Ok(Target::Unknown(at));
                    }
                }
            }
        }
        Err(self.gap(
            at,
            "Vet cannot resolve this callback table entry to an inspectable procedure or nil.",
        ))
    }

    pub(super) fn callback_literal(
        &mut self,
        at: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<Option<Value>> {
        let Some(ty) = self.role(at, "type") else {
            return Ok(None);
        };
        let Some((_, Some(ty))) =
            values::callback_shape(self.r, ty, depth, |a, d| self.step(a, d))?
        else {
            return Ok(None);
        };
        self.build_callback_table(at, ty, frame, depth).map(Some)
    }

    pub(super) fn typed_dispatch_value(
        &mut self,
        name: Ref,
        ty: Ref,
        init: Option<Ref>,
        frame: &Frame,
        depth: usize,
    ) -> Result<Option<Value>> {
        let integer = self.r.native_builtin(ty, "int");
        if integer || self.r.native_builtin(ty, "bool") {
            let value = match init {
                Some(v) => self.expr(v, frame, depth + 1)?,
                None if integer => Value::Int(0),
                None => Value::Bool(false),
            };
            if !matches!((integer,value),
                (true,Value::Int(_) | Value::UnknownInt) | (false,Value::Bool(_) | Value::UnknownBool)) {
                return Err(self.gap(name,"The scalar initializer needs a verified conversion."));
            }
            return Ok(Some(self.new_integer_binding(name, value)));
        }
        let Some((_, array)) = values::callback_shape(self.r, ty, depth, |a, d| self.step(a, d))?
        else {
            return Ok(None);
        };
        let value = match (array, init) {
            (Some(array), None) => self.build_callback_table(name, array, frame, depth + 1)?,
            (Some(array), Some(v))
                if self.kind(v) == "Compound" && self.role(v, "type").is_none() =>
            {
                self.build_callback_table(v, array, frame, depth + 1)?
            }
            (Some(_), Some(v)) => {
                let val = self.expr(v, frame, depth + 1)?;
                if !matches!(val, Value::CallbackTable(_)) {
                    return Err(self.gap(
                        v,
                        "The callback table initializer needs a verified fixed array.",
                    ));
                }
                val
            }
            (None, None) => Value::Callback(Target::Nil),
            (None, Some(v)) => Value::Callback(self.callback_value(v, frame, depth + 1)?),
        };
        Ok(Some(value))
    }

    fn build_callback_table(
        &mut self,
        at: Ref,
        ty: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<Value> {
        let len = self.field(ty, "len")?;
        let elems = self.s(at).group(at.node, "elems");
        let size = if self.text(len) == "?" {
            elems.len()
        } else {
            self.r
                .constant_int(len)
                .and_then(|v| usize::try_from(v).ok())
                .ok_or_else(|| self.gap(len, "The callback table needs a known fixed length."))?
        };
        if elems.len() > size {
            return Err(self.gap(at, "The callback table has too many initializers."));
        }
        let mut targets = Vec::new();
        for i in 0..size {
            self.step(at, depth)?;
            let target = if let Some(&node) = self.s(at).group(at.node, "elems").get(i) {
                self.callback_value(Ref { node, ..at }, frame, depth + 1)?
            } else {
                Target::Nil
            };
            targets.push(target);
        }
        let id = self.callbacks.tables.len();
        self.callbacks.tables.push(targets.into_boxed_slice());
        Ok(Value::CallbackTable(id))
    }

    pub(super) fn table_binding(&self, expr: Ref, frame: &Frame) -> Option<usize> {
        if self.kind(expr) != "Ident" {
            return None;
        }
        match frame.get(self.text(expr)) {
            Some(Value::CallbackTable(id)) => Some(*id),
            _ => None,
        }
    }

    pub(super) fn table_source(
        &mut self,
        base: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<Option<usize>> {
        if self.kind(base) != "Ident" {
            return Ok(None);
        }
        if frame.contains_key(self.text(base)) {
            return Ok(self.table_binding(base, frame));
        }
        if let Some(v) = values::constant(self.r, base) {
            if let Some(&id) = self.callbacks.constants.get(&v) {
                return Ok(Some(id));
            }
            if self.kind(v) == "Compound" {
                if let Some(Value::CallbackTable(id)) =
                    self.callback_literal(v, &Frame::new(), depth + 1)?
                {
                    self.callbacks.constants.insert(v, id);
                    return Ok(Some(id));
                }
            }
        }
        Ok(None)
    }
    fn table_index(
        &mut self,
        at: Ref,
        id: usize,
        frame: &Frame,
        by_target: bool,
        depth: usize,
    ) -> Result<usize> {
        let sub = self.field(at, "index")?;
        // A computed subscript could replace the table or introduce another
        // effect. Require a stable lookup before selecting a target.
        if !self.simple_bound(sub) {
            return Err(self.gap(
                sub,
                "This callback table index needs a stable value and evaluation-order proof.",
            ));
        }
        let size = self.callbacks.tables[id].len();
        match self.expr(sub, frame, depth + 1)? {
            Value::Int(i) => {
                let slot = self.sequence_offset(at, i, size)?;
                if slot < size { Ok(slot) } else { Err(Stop::Trap) }
            }
            Value::UnknownInt if size == 0 => Err(Stop::Trap),
            Value::UnknownInt => {
                // Checked out-of-bounds paths trap. Every continuing slot is
                // considered, using the existing execution and branch budgets.
                self.feasibility_gap.get_or_insert_with(|| Event::at(self.r, sub,
                    "The selected callback depends on a runtime index whose exact value is unproved.")
                    .with_context(self.r, self.r.sources[sub.file].text(sub.node), &self.calls, self.detailed));
                // Selecting one value may collapse duplicate targets. A write
                // still needs every possible destination, even for equal slots.
                if by_target && !self.callbacks.distinct_slots.contains_key(&id) {
                    let mut seen = HashSet::new();
                    let mut choices = Vec::new();
                    for i in 0..size {
                        self.step(sub, depth)?;
                        if seen.insert(self.callbacks.tables[id][i]) {
                            choices.push(i);
                        }
                    }
                    self.callbacks.distinct_slots.insert(id, choices);
                }
                let count = if by_target {
                    self.callbacks.distinct_slots[&id].len()
                } else {
                    size
                };
                let (mut lo, mut hi) = (0, count);
                while hi - lo > 1 {
                    self.step(sub, depth)?;
                    let mid = lo + (hi - lo) / 2;
                    if self.decisions.next().ok_or(Stop::Branch(sub))? {
                        hi = mid
                    } else {
                        lo = mid
                    }
                }
                Ok(if by_target {
                    self.callbacks.distinct_slots[&id][lo]
                } else {
                    lo
                })
            }
            _ => Err(self.gap(
                sub,
                "The callback table index has no verified integer value.",
            )),
        }
    }

    pub(super) fn read_table(
        &mut self,
        at: Ref,
        id: usize,
        frame: &Frame,
        depth: usize,
    ) -> Result<Value> {
        let i = self.table_index(at, id, frame, true, depth)?;
        Ok(Value::Callback(self.callbacks.tables[id][i]))
    }

    pub(super) fn store_callback(
        &mut self,
        at: Ref,
        base: Ref,
        id: usize,
        rhs: Ref,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<()> {
        let i = self.table_index(at, id, frame, false, depth)?;
        let target = self.callback_value(rhs, frame, depth + 1)?;
        // Table handles denote immutable snapshots. Copy work counts toward
        // the same budget as visiting the original entries.
        for _ in 0..self.callbacks.tables[id].len() {
            self.step(at, depth)?;
        }
        let mut entries = self.callbacks.tables[id].clone();
        entries[i] = target;
        let updated = self.callbacks.tables.len();
        self.callbacks.tables.push(entries);
        frame.insert(self.text(base).into(), Value::CallbackTable(updated));
        self.coverage.checked(at);
        Ok(())
    }

    pub(super) fn table_range(
        &mut self,
        at: Ref,
        range: Ref,
        id: usize,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<Option<Value>> {
        let names = self.list(at, "names");
        if !(1..=2).contains(&names.len())
            || names
                .iter()
                .any(|n| self.kind(*n) != "Ident" || frame.contains_key(self.text(*n)))
            || ["value_type", "index_type", "init", "label"]
                .iter()
                .any(|k| self.role(at, k).is_some())
            || self.s(at).group(at.node, "bindings") != self.s(at).group(at.node, "names")
            || !matches!(self.s(at).node(at.node).op.as_str(), "" | "reverse")
        {
            return Err(self.gap(
                at,
                "This callback loop needs plain by-value bindings and a fixed iteration order.",
            ));
        }
        let local = self.table_binding(range, frame).is_some();
        let size = self.callbacks.tables[id].len();
        let body = self.field(at, "body")?;
        let mut result = None;
        for iter in 0..size {
            self.step(at, depth)?;
            let i = if self.s(at).node(at.node).op == "reverse" {
                size - 1 - iter
            } else {
                iter
            };
            let current = if local {
                self.table_binding(range, frame).ok_or_else(|| {
                    self.gap(
                        range,
                        "The iterated callback table lost its verified contents.",
                    )
                })?
            } else {
                id
            };
            if self.callbacks.tables[current].len() != size {
                return Err(self.gap(range, "The iterated table changed shape."));
            }
            let val = self.callbacks.tables[current][i];
            if self.text(names[0]) != "_" {
                frame.insert(self.text(names[0]).into(), Value::Callback(val));
            }
            if let Some(n) = names.get(1) {
                if self.text(*n) != "_" {
                    frame.insert(self.text(*n).into(), Value::Int(i as i32));
                }
            }
            result = self.block(body, frame, depth + 1)?;
            if result.is_some() {
                break;
            }
        }
        for n in names {
            frame.remove(self.text(n));
        }
        self.coverage.checked(range);
        Ok(result)
    }

    fn integer_is_addressed(&mut self, name: Ref) -> bool {
        let src = &self.r.sources[name.file];
        let addressed = self.address_names.entry(name.file).or_insert_with(|| {
            // Syntax index shared by all bounded paths; no procedure bodies
            // are executed here. A same-named local only gets an extra cell.
            if !src.raw.contains('&') {
                return HashSet::new();
            }
            src.nodes
                .iter()
                .enumerate()
                .filter(|(_, n)| n.kind == "Unary" && n.op == "&")
                .filter_map(|(i, _)| src.role(NodeId(i), "expr"))
                .map(|id| src.node(id))
                .filter(|n| n.kind == "Ident")
                .map(|n| n.name)
                .collect()
        });
        addressed.contains(&src.node(name.node).name)
    }

    pub(super) fn new_integer_binding(&mut self, name: Ref, value: Value) -> Value {
        let Value::Int(n) = value else { return value };
        if !self.integer_is_addressed(name) {
            return value;
        }
        let i = self.callbacks.integers.len();
        self.callbacks.integers.push(Some(n));
        Value::IntLocal(i)
    }

    pub(super) fn local_read(&self, at: Ref, id: usize) -> Result<Value> {
        self.callbacks.integers[id].map(Value::Int).ok_or_else(|| {
            Stop::Violation(Event::at(
                self.r,
                at,
                "Access through a pointer after the local integer's scope ended.",
            ))
        })
    }

    pub(super) fn end_integer(&mut self, id: usize) {
        self.callbacks.integers[id] = None;
    }

    pub(super) fn scalar_store(
        &mut self,
        stmt: Ref,
        lhs: Ref,
        rhs: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<bool> {
        let indirect = self.kind(lhs) == "Deref";
        let base = if indirect {
            self.field(lhs, "expr")?
        } else {
            lhs
        };
        if self.kind(base) != "Ident" {
            return Ok(false);
        }
        let (id, slot) = match (frame.get(self.text(base)), indirect) {
            (Some(Value::IntAddress(id)), true) | (Some(Value::IntLocal(id)), false) => (*id, None),
            (Some(Value::ElementSlot(id, index)), false) => (*id, Some(*index)),
            _ => return Ok(false),
        };
        if (indirect || slot.is_some()) && !self.sequenced_calls {
            return Err(self.gap(stmt,"A callback writes through a borrow in an expression with unproved evaluation order."));
        }
        if let Some(index) = slot {
            self.require_writable(lhs, id)?;
            let kind = self.allocations[id].elements;
            if kind != values::Elements::Integers {
                // A reference binding denotes the outer slot. Recheck the
                // backing after evaluating the source, even for a fresh row.
                if self.s(stmt).node(stmt.node).op != "=" ||
                    !(self.inert_argument(rhs, frame) ||
                        self.kind(rhs) == "Call" && self.role(rhs,"callee").is_some_and(|c| self.r.native_builtin(c,"make"))
                        && self.list(rhs,"args").iter().skip(1).all(|v| self.inert_argument(*v,frame))) {
                    return Err(self.gap(rhs,"This borrowed slot needs an independent assignment source."));
                }
                let value = self.expr(rhs, frame, depth + 1)?;
                self.live(lhs,id)?;
                match kind {
                    values::Elements::Bytes if value.plain_scalar() => {
                        self.allocations[id].entries.insert(index, value.stored_byte());
                    }
                    values::Elements::Plain if value.plain_scalar() => {}
                    values::Elements::Slices if matches!(value, Value::Slice { id, .. } if self.allocations[id].elements == values::Elements::Integers)
                        || matches!(value, Value::EmptyRow) => {
                        self.allocations[id].entries.insert(index, value);
                    }
                    _ => return Err(self.gap(rhs, "This row assignment needs a matching header and element proof.")),
                }
                self.coverage.checked(lhs);
                return Ok(true);
            }
        }
        let prior = if let Some(index) = slot {
            if !self.simple_bound(rhs) {
                return Err(self.gap(rhs, "The update of a borrowed element needs a separate evaluation-order proof."));
            }
            self.element_value(lhs, id, index)?
        } else {
            self.local_read(lhs, id)?
        };
        let Value::Int(old) = prior else {
            return Err(self.gap(lhs,"The previous integer value is unknown."));
        };
        let n = self.integer(rhs, frame, depth + 1)?;
        let v = match self.s(stmt).node(stmt.node).op.as_str() {
            "=" => Some(n),
            "+=" => old.checked_add(n),
            "-=" => old.checked_sub(n),
            _ => None,
        }
        .ok_or_else(|| {
            self.gap(
                stmt,
                "The integer update or its width needs a separate proof.",
            )
        })?;
        if let Some(index) = slot {
            self.allocations[id].entries.insert(index, Value::Int(v));
        } else {
            self.callbacks.integers[id] = Some(v);
        }
        self.coverage.checked(lhs);
        Ok(true)
    }
}
