//! Fixed arrays copy their procedure values. Each indirect call still uses the
//! ordinary procedure interpreter and the current execution's storage.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Target {
    Body(Ref),
    Nil,
    Unknown(Ref),
}

// Snapshots are immutable. Each fixed binding owns a location pointing
// at its current snapshot. Every slice, including a reslice, retains that
// location and a range in the original array, never a frozen target list.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Window {
    pub(super) owner: usize,
    pub(super) start: usize,
    pub(super) len: usize,
}

#[derive(Default)]
pub(super) struct Callbacks {
    tables: Vec<Box<[Target]>>,
    locations: Vec<Option<usize>>,
    integers: Vec<Option<i32>>,
    constants: HashMap<Ref, usize>,
    distinct_slots: HashMap<(usize, usize, usize), Vec<usize>>,
}

impl Callbacks {
    fn location(&mut self, snapshot: usize) -> usize {
        let id = self.locations.len();
        self.locations.push(Some(snapshot));
        id
    }

    pub(super) fn live(&self, owner: usize) -> bool {
        self.locations[owner].is_some()
    }

    pub(super) fn expire(&mut self, owner: usize) {
        self.locations[owner] = None;
    }

    pub(super) fn window(&self, value: Value) -> Option<Window> {
        match value {
            Value::CallbackTable(owner) => {
                let id = self.locations[owner]?;
                Some(Window { owner, start: 0, len: self.tables[id].len() })
            }
            Value::CallbackWindow(view) => Some(view),
            _ => None,
        }
    }
}

impl Execution<'_, '_> {
    pub(super) fn bind_table_value(&mut self, at: Ref, value: Value) -> Result<Value> {
        let Value::CallbackTable(owner) = value else { return Ok(value) };
        let id = self.table_snapshot(at, owner)?;
        Ok(Value::CallbackTable(self.callbacks.location(id)))
    }

    fn table_snapshot(&self, at: Ref, owner: usize) -> Result<usize> {
        self.callbacks.locations[owner].ok_or_else(|| Stop::Violation(Event::at(
            self.r, at, "Access through a callback slice after its backing array's scope ended.",
        )))
    }

    pub(super) fn assign_table(&mut self, at: Ref, owner: usize, value: Value) -> Result<()> {
        let Value::CallbackTable(source) = value else {
            return Err(self.gap(at, "Replacing a callback array requires a fixed array value."));
        };
        let old = self.table_snapshot(at, owner)?;
        let new = self.table_snapshot(at, source)?;
        if self.callbacks.tables[old].len() != self.callbacks.tables[new].len() {
            return Err(self.gap(at, "The callback arrays have different lengths."));
        }
        self.callbacks.locations[owner] = Some(new);
        Ok(())
    }

    pub(super) fn callback_slice_type(&mut self, ty: Ref, depth: usize) -> Result<bool> {
        let ty = self.unalias(ty, depth)?;
        if self.kind(ty) != "ArrayType" || self.role(ty, "len").is_some()
            || !self.s(ty).node(ty.node).op.is_empty() {
            return Ok(false);
        }
        self.callback_type(self.field(ty, "elem")?, depth + 1)
    }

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
                let (id, i) = self.table_index(at, id, frame, true, depth + 1)?;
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
            if let Some(v) = init {
                if self.callback_slice_type(ty, depth)? {
                    let value = self.expr(v, frame, depth + 1)?;
                    if matches!(value, Value::CallbackWindow(_)) {
                        return Ok(Some(value));
                    }
                    return Err(self.gap(v, "The callback slice needs a known backing array."));
                }
            }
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
        Ok(Value::CallbackTable(self.callbacks.location(id)))
    }

    pub(super) fn table_binding(&self, expr: Ref, frame: &Frame) -> Option<Window> {
        if self.kind(expr) != "Ident" {
            return None;
        }
        self.callbacks.window(*frame.get(self.text(expr))?)
    }

    pub(super) fn table_source(
        &mut self,
        base: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<Option<Window>> {
        if self.kind(base) != "Ident" {
            return Ok(None);
        }
        if frame.contains_key(self.text(base)) {
            return Ok(self.table_binding(base, frame));
        }
        if let Some(v) = values::constant(self.r, base) {
            if let Some(&id) = self.callbacks.constants.get(&v) {
                return Ok(self.callbacks.window(Value::CallbackTable(id)));
            }
            if self.kind(v) == "Compound" {
                if let Some(Value::CallbackTable(id)) =
                    self.callback_literal(v, &Frame::new(), depth + 1)?
                {
                    self.callbacks.constants.insert(v, id);
                    return Ok(self.callbacks.window(Value::CallbackTable(id)));
                }
            }
        }
        Ok(None)
    }
    fn table_index(
        &mut self,
        at: Ref,
        view: Window,
        frame: &Frame,
        by_target: bool,
        depth: usize,
    ) -> Result<(usize, usize)> {
        let sub = self.field(at, "index")?;
        // A computed subscript could replace the table or introduce another
        // effect. Require a stable lookup before selecting a target.
        if !self.simple_bound(sub) {
            return Err(self.gap(
                sub,
                "This callback table index needs a stable value and evaluation-order proof.",
            ));
        }
        let size = view.len;
        let relative = match self.expr(sub, frame, depth + 1)? {
            Value::Int(i) => {
                let slot = self.sequence_offset(at, i, size)?;
                if slot >= size { return Err(Stop::Trap(Some(at))); }
                slot
            }
            Value::UnknownInt if size == 0 => return Err(Stop::Trap(Some(at))),
            Value::UnknownInt => {
                // Checked out-of-bounds paths trap. Every continuing slot is
                // considered, using the existing execution and branch budgets.
                self.feasibility_gap.get_or_insert_with(|| Event::at(self.r, sub,
                    "The selected callback depends on a runtime index whose exact value is unproved.")
                    .with_context(self.r, self.r.sources[sub.file].text(sub.node), &self.calls, self.detailed));
                // Selecting one value may collapse duplicate targets. A write
                // still needs every possible destination, even for equal slots.
                let id = self.table_snapshot(at, view.owner)?;
                let key = (id, view.start, size);
                if by_target && !self.callbacks.distinct_slots.contains_key(&key) {
                    let mut seen = HashSet::new();
                    let mut choices = Vec::new();
                    for i in 0..size {
                        self.step(sub, depth)?;
                        if seen.insert(self.callbacks.tables[id][view.start + i]) {
                            choices.push(i);
                        }
                    }
                    self.callbacks.distinct_slots.insert(key, choices);
                }
                let count = if by_target {
                    self.callbacks.distinct_slots[&key].len()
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
                if by_target {
                    self.callbacks.distinct_slots[&key][lo]
                } else {
                    lo
                }
            }
            _ => return Err(self.gap(
                sub,
                "The callback table index has no verified integer value.",
            )),
        };
        Ok((self.table_snapshot(at, view.owner)?, view.start + relative))
    }

    pub(super) fn read_table(
        &mut self,
        at: Ref,
        view: Window,
        frame: &Frame,
        depth: usize,
    ) -> Result<Value> {
        let (id, i) = self.table_index(at, view, frame, true, depth)?;
        Ok(Value::Callback(self.callbacks.tables[id][i]))
    }

    pub(super) fn store_callback(
        &mut self,
        at: Ref,
        view: Window,
        rhs: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<()> {
        if (!self.known_slot(at, frame) || !self.callbacks.live(view.owner))
            && !matches!(self.kind(rhs), "Ident" | "Procedure") {
            return Err(self.gap(at, "Separate the computed callback source and destination to establish which access occurs first."));
        }
        let (_, i) = self.table_index(at, view, frame, false, depth)?;
        let target = self.callback_value(rhs, frame, depth + 1)?;
        self.replace_callbacks(at, view.owner, [(i, target)], depth)
    }

    pub(super) fn replace_callbacks(
        &mut self,
        at: Ref,
        owner: usize,
        edits: impl IntoIterator<Item = (usize, Target)>,
        depth: usize,
    ) -> Result<()> {
        // All aliases of this location observe the same committed edits.
        // Keep the original charge for taking a complete snapshot.
        let id = self.table_snapshot(at, owner)?;
        for _ in 0..self.callbacks.tables[id].len() {
            self.step(at, depth)?;
        }
        let mut entries = self.callbacks.tables[id].clone();
        for (i, target) in edits {
            entries[i] = target;
        }
        let updated = self.callbacks.tables.len();
        self.callbacks.tables.push(entries);
        self.callbacks.locations[owner] = Some(updated);
        self.coverage.checked(at);
        Ok(())
    }

    pub(super) fn table_range(
        &mut self,
        at: Ref,
        range: Ref,
        view: Window,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<Flow> {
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
        let size = view.len;
        let body = self.field(at, "body")?;
        let mut result = Flow::Next;
        for iter in 0..size {
            self.step(at, depth)?;
            let i = if self.s(at).node(at.node).op == "reverse" {
                size - 1 - iter
            } else {
                iter
            };
            // A named slice can be rebound while its original trip count
            // is still in force. Only use the captured extent if the header
            // still designates that window. Slot writes remain visible.
            if iter > 0 && local && self.table_binding(range, frame) != Some(view) {
                return Err(self.gap(range, "The iterated callback slice changed identity or extent. Iterate over a separate copy of the slice header."));
            }
            let current = self.table_snapshot(range, view.owner)?;
            let val = self.callbacks.tables[current][view.start + i];
            if self.text(names[0]) != "_" {
                frame.insert(self.text(names[0]).into(), Value::Callback(val));
            }
            if let Some(n) = names.get(1) {
                if self.text(*n) != "_" {
                    frame.insert(self.text(*n).into(), Value::Int(i as i32));
                }
            }
            if let Some(exit) = self.block(body, frame, depth + 1)?.loop_exit() {
                result = exit;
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
                    values::Elements::Plain if value.plain_scalar() => self.store_plain(id, index, value),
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

impl Execution<'_, '_> {
    // Both arms must be free of implicit cleanup and deferred result
    // changes, even if only one arm is reached in this invocation.
    fn owned_body(&mut self, body: Ref, depth: usize) -> Result<bool> {
        self.step(body, depth)?;
        if self.kind(body) != "Block" {
            return Ok(false);
        }
        let s = &self.r.sources[body.file];
        for &node in s.node(body.node).children.iter() {
            let at = Ref { node, ..body };
            self.step(at, depth + 1)?;
            match self.kind(at) {
                "Declaration" if crate::scoped::names(s, node).is_empty() => {}
                "Assignment" | "Return" | "ExpressionStatement" => {}
                "If" if self.role(at, "init").is_none() => {
                    for arm in [Some(self.field(at, "body")?), self.role(at, "else")].into_iter().flatten() {
                        if !self.owned_body(arm, depth + 2)? {
                            return Ok(false);
                        }
                    }
                }
                _ if comment_group(s, node) => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    // Interpret the returning path, rather than inferring a length or
    // assuming successful allocation from purity. Retain exact identities
    // only for disjoint, fresh, entire buffers after scope cleanup.
    pub(super) fn owned_call(
        &mut self,
        proc: Ref,
        sig: Ref,
        site: Ref,
        args: &[Value],
        depth: usize,
    ) -> Result<Option<Value>> {
        let Some(fields) = self.role(sig, "results") else {
            return Ok(None);
        };
        let s = &self.r.sources[proc.file];
        let results = &s.node(fields.node).children;
        let Some(&head) = results.first() else {
            return Ok(None);
        };
        if !s
            .role(head, "type")
            .is_some_and(|t| s.node(t).kind == "ArrayType" && s.role(t, "len").is_none())
        {
            return Ok(None);
        }
        let Some(bindings) = self.checked_bindings(proc, site, None) else {
            return Ok(None);
        };
        let int = |t| {
            self.r.native_builtin(t, "int")
                || matches!(self.r.bound_type(t,&bindings),
            Some(crate::semantics::Type::Scalar{name,..}) if name=="int")
        };
        let mut frame = Frame::new();
        let mut outputs = Vec::new();
        for &node in results.iter() {
            let field = Ref { node, ..proc };
            self.step(field, depth)?;
            if self.kind(field) != "Field"
                || self.role(field, "default").is_some()
                || !s.group(node, "attributes").is_empty()
                || !self.role(field, "type").is_some_and(|ty| {
                    self.kind(ty) == "ArrayType"
                        && self.role(ty, "len").is_none()
                        && self.role(ty, "elem").is_some_and(int)
                })
            {
                return Ok(None);
            }
            let names = self.list(field, "names");
            if names.is_empty() {
                outputs.push(String::new());
            }
            for n in names {
                let name = self.text(n).to_owned();
                frame.insert(name.clone(), Value::EmptyRow);
                outputs.push(name);
            }
        }
        if self.role(sig, "params").is_some_and(|params| {
            s.node(params.node).children.iter().any(|&n| {
                s.node(n).data["variadic"] == true
                    || s.role(n, "default").is_some()
                    || !s.group(n, "attributes").is_empty()
            })
        }) {
            return Ok(None);
        }
        let params = self.r.fields(sig, "params");
        if args.len() != params.len() {
            return Ok(None);
        }
        for ((name, t), &v) in params.into_iter().zip(args) {
            let Some(ty) = t else { return Ok(None) };
            match v {
                Value::Int(_) if int(ty) => {}
                Value::Callback(Target::Body(body))
                    if self.kind(ty) == "ProcedureType"
                        && self.s(body).node(body.node).data["pure"] == true
                        && self.proofs.is_some_and(|p| p.checked_monomorphic(body)) => {}
                _ => return Ok(None),
            }
            frame.insert(name, v);
        }
        let body = self.field(proc, "body")?;
        let statements = &s.node(body.node).children;
        // Exclude deferred rewrites and implicit cleanup until their effect
        // on the returned value can be established independently.
        if !self.owned_body(body, depth)? {
            return Ok(None);
        }
        let mark = self.allocations.len();
        self.output_frames.push((proc, outputs, bindings));
        let value = match statements.as_ref() {
            [n] if s.node(*n).kind == "ExpressionStatement" => self.expr(
                self.field(Ref { node: *n, ..proc }, "expr")?,
                &frame,
                depth + 1,
            )?,
            _ => {
                let Flow::Return(value) = self.block(body, &mut frame, depth + 1)? else {
                    return Err(self.gap(site, "The function needs an established returning path."));
                };
                value
            }
        };
        let (_, outputs, _) = self.output_frames.pop().unwrap();
        let vs = match value {
            Value::Results(id) => self.results[id].clone(),
            _ => vec![value],
        };
        let mut distinct = HashSet::new();
        if vs.len() != outputs.len() {
            return Err(self.gap(site, "Unresolved owner count."));
        }
        for v in vs {
            let Value::Slice { id, start: 0, len } = v else {
                return Err(self.gap(
                    site,
                    "The function must return a whole buffer for this summary.",
                ));
            };
            let slot = &self.allocations[id];
            if id < mark
                || len != slot.len
                || slot.local
                || slot.region.is_some()
                || self.released(id)
                || slot.elements != values::Elements::Integers
                || !distinct.insert(id)
            {
                return Err(self.gap(
                    site,
                    "Vet needs distinct, live, independently allocated results.",
                ));
            }
            self.record(
                site,
                format!(
                    "Transfer ownership of allocation {} from the checked function.",
                    id + 1
                ),
            );
        }
        Ok(Some(value))
    }

    fn checked_bindings(
        &mut self,
        proc: Ref,
        call: Ref,
        outer: Option<&crate::semantics::Substitutions>,
    ) -> Option<crate::semantics::Substitutions> {
        let proofs = self.proofs?;
        if proofs.checked_monomorphic(proc) {
            return Some(Default::default());
        }
        let instances = proofs.instances.get(&proc)?;
        let shapes = self
            .reader_shapes
            .get_or_insert_with(|| Box::new(values::Shapes::new(self.r, self.folded)));
        let bindings = shapes.specialization_in(proc, call, outer)?;
        instances.contains(&bindings).then_some(bindings)
    }

    // An exact projection can establish both the value on success and the
    // particular read on failure. The checked fn summary alone proves neither.
    pub(super) fn reader_projection(
        &mut self,
        mut proc: Ref,
        call: Ref,
        inputs: &[Value],
    ) -> Option<(Ref, Ref, Value)> {
        use crate::semantics::Type;
        let proofs = self.proofs?;
        let mut bindings = self.checked_bindings(proc, call, None)?;
        let mut forwarded_direct = false;
        // At most one callback and one direct forwarding call with the slice passed unchanged
        // to the actual function value. Do not infer a target from a type.
        let mut forwarded = None;
        loop {
            let s = &self.r.sources[proc.file];
            let at = |node| Ref { node, ..proc };
            let signature = s.role(proc.node, "type")?;
            if s.node(proc.node).data["pure"] != true || has_directive(s.text(signature), &[]) {
                return None;
            }
            let int = |t| {
                self.r.native_builtin(at(t), "int")
                    || matches!(self.r.bound_type(at(t), &bindings), Some(Type::Scalar {name,..}) if name == "int")
            };
            let [result] = s.node(s.role(signature, "results")?).children.as_ref() else {
                return None;
            };
            if s.role(*result, "default").is_some()
                || !s.group(*result, "attributes").is_empty()
                || !int(s.role(*result, "type")?)
            {
                return None;
            }
            let params = &s.node(s.role(signature, "params")?).children;
            let values = forwarded
                .as_ref()
                .map(std::slice::from_ref)
                .unwrap_or(inputs);
            if params.len() != values.len() {
                return None;
            }
            let (mut data, mut callback) = (None, None);
            for (&field, &value) in params.iter().zip(values) {
                let [name] = s.group(field, "names") else {
                    return None;
                };
                if s.role(field, "default").is_some()
                    || s.node(field).data["variadic"] == true
                    || !s.group(field, "attributes").is_empty()
                {
                    return None;
                }
                let typ = s.role(field, "type")?;
                match value {
                    Value::Slice { .. } | Value::EmptyRow
                        if s.node(typ).kind == "ArrayType"
                            && s.node(typ).op.is_empty()
                            && s.role(typ, "len").is_none()
                            && data.is_none() =>
                    {
                        let elem = at(s.role(typ, "elem")?);
                        let ty = |key: &str| {
                            self.r.native_builtin(elem, key)
                                || matches!(self.r.bound_type(elem,&bindings),Some(Type::Scalar{name,..}) if name==key)
                        };
                        if let Value::Slice { id, .. } = value {
                            match self.allocations[id].elements {
                                values::Elements::Integers if ty("int") => {}
                                values::Elements::Bytes if ty("u8") || ty("byte") => {}
                                values::Elements::Plain
                                    if ["u16", "i16", "u32", "i32", "i8"].iter().any(|k| ty(k)) => {
                                }
                                _ => return None,
                            }
                        }
                        data = Some((at(*name), value));
                    }
                    Value::Callback(Target::Body(body))
                        if forwarded.is_none() && proofs.checked_monomorphic(body) =>
                    {
                        callback = Some((at(*name), body))
                    }
                    _ => return None,
                }
            }
            let (param, view) = data?;
            let body = s.role(proc.node, "body")?;
            let [stmt] = s.node(body).children.as_ref() else {
                return None;
            };
            let expr = match s.node(*stmt).kind.as_str() {
                "Return" => {
                    let [v] = s.group(*stmt, "values") else {
                        return None;
                    };
                    *v
                }
                "ExpressionStatement" => s.role(*stmt, "expr")?,
                _ => return None,
            };
            if let Some((formal, target)) = callback {
                let [arg] = s.group(expr, "args") else {
                    return None;
                };
                let callee = s.role(expr, "callee")?;
                if s.node(expr).kind != "Call"
                    || s.node(callee).kind != "Ident"
                    || s.node(expr).spans.contains_key("ellipsis")
                    || self.r.symbol(at(callee))? != self.r.symbol(formal)?
                    || s.node(*arg).kind != "Ident"
                    || self.r.symbol(at(*arg))? != self.r.symbol(param)?
                {
                    return None;
                }
                proc = target;
                forwarded = Some(view);
                bindings.clear();
                continue;
            }
            let mut expr = expr;
            if s.node(expr).kind == "Call" && !s.node(expr).spans.contains_key("ellipsis") {
                let [arg] = s.group(expr, "args") else {
                    return None;
                };
                let callee = at(s.role(expr, "callee")?);
                if self.r.native_builtin(callee, "int") {
                    expr = *arg;
                } else {
                    if forwarded_direct
                        || s.node(*arg).kind != "Ident"
                        || self.r.symbol(at(*arg))? != self.r.symbol(param)?
                        || self.kind(callee) != "Ident"
                    {
                        return None;
                    }
                    let decl = self.r.symbols[self.r.symbol(callee)?].reference;
                    let target = *self.procedures.get(&decl)?;
                    bindings = self.checked_bindings(target, at(expr), Some(&bindings))?;
                    proc = target;
                    forwarded_direct = true;
                    forwarded = Some(view);
                    continue;
                }
            }
            let base = s.role(expr, "expr")?;
            if s.node(expr).kind != "Index"
                || s.node(base).kind != "Ident"
                || self.r.symbol(at(base))? != self.r.symbol(param)?
                || !self.simple_bound(at(s.role(expr, "index")?))
            {
                return None;
            }
            return Some((at(expr), param, view));
        }
    }

    pub(super) fn read_projection(
        &mut self,
        call: Ref,
        input: Ref,
        access: Ref,
        param: Ref,
        view: Value,
        depth: usize,
    ) -> Result<Value> {
        if matches!(view, Value::EmptyRow) {
            if self
                .role(access, "index")
                .is_some_and(|i| self.kind(i) == "Literal")
            {
                return Err(Stop::Trap(None));
            }
            return Err(self.gap(
                call,
                "Check the index expression before reading the empty slice.",
            ));
        }
        let Value::Slice { id, .. } = view else {
            return Err(self.gap(call, "Unknown reader input."));
        };
        let inputs = Frame::from([(self.text(param).to_owned(), view)]);
        let result = self.index(access, &inputs, depth);
        if self.released(id) {
            // A stale argument alone does not prove an actual invalid read.
            // Bounds traps and unknown indices cannot provide a witness.
            if matches!(result, Err(Stop::Violation(_))) {
                self.record(
                    access,
                    format!(
                        "The checked fn reads '{}' before returning.",
                        self.text(access)
                    ),
                );
                return Err(self.ended(call, id));
            }
            if matches!(result, Err(Stop::Trap(Some(at))) if at == access) {
                return Err(self.gap(input, "The checked fn requires live input. This argument aliases released storage at call entry. The bounds check would trap before the read. Vet cannot prove an invalid access. Move cleanup after the call and check the index against the slice length."));
            }
            return Err(self.released_argument(input));
        }
        let Some((owner, index)) = result? else {
            return Err(self.gap(call, "Unknown reader extent."));
        };
        self.coverage.checked(access);
        self.record(
            call,
            format!("Read '{}' through the checked function.", self.text(access)),
        );
        if self.allocations[owner].elements == values::Elements::Plain {
            return Ok(self.allocations[owner].entries.get(&index).copied().unwrap_or(Value::UnknownInt));
        }
        match self
            .element_value(access, owner, index)?
            .comparison_operand()
        {
            v @ Value::Int(_) => Ok(v),
            _ => Ok(Value::UnknownInt),
        }
    }
}
