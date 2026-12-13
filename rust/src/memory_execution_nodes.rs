//! Small concrete record graphs. A pointer identifies one object, never all
//! objects allocated at a source location. Only directly resolved, ordinary
//! records with supported fields are admitted; all other layouts stay opaque.
use super::*;
#[derive(Default)]
pub(super) struct Nodes {
    objects: Vec<Object>,
    layouts: HashMap<Ref, HashMap<String, Value>>,
    // Declaration order, including grouped fields. Never use hash iteration
    // to decide which allocation a positional initializer refers to.
    order: HashMap<Ref, Vec<Ref>>,
}
#[derive(Clone, Copy)]
enum Storage {
    Local,
    Heap,
    Arena(arenas::Region),
}
struct Object {
    ty: Ref,
    storage: Storage,
    live: bool,
    fields: HashMap<String, Value>,
    cell: Option<Value>,
}
impl Nodes {
    pub(super) fn has_objects(&self) -> bool {
        !self.objects.is_empty()
    }
}
impl Execution<'_, '_> {
    pub(super) fn record_type(&mut self, ty: Ref, depth: usize) -> Result<Option<Ref>> {
        values::record_type(self.r, ty, depth, |at, level| self.step(at, level))
    }

    pub(super) fn scalar_slice(&mut self, ty: Ref, depth: usize) -> Result<bool> {
        let ty = self.unalias(ty, depth)?;
        Ok(self.role(ty, "len").is_none() && self.flat_elements(ty, depth)?.is_some())
    }

    fn layout(&mut self, ty: Ref, depth: usize) -> Result<Ref> {
        let t = self
            .record_type(ty, depth)?
            .ok_or_else(|| self.gap(ty, "This allocation requires a resolved record layout."))?;
        if self.nodes.layouts.contains_key(&t) {
            return Ok(t);
        }
        let s = &self.r.sources[t.file];
        if self.kind(t) != "StructType"
            || !s.node(t.node).op.is_empty()
            || self.role(t, "params").is_some()
            || has_directive(self.text(t), &[])
        {
            return Err(self.gap(
                t,
                "This record has a layout outside the checked pointer graph.",
            ));
        }
        let mut fields = HashMap::new();
        let mut order = vec![];
        let group = self.field(t, "fields")?;
        for &node in s.node(group.node).children.iter() {
            if super::super::comment_group(s, node) {
                continue;
            }
            let f = Ref { node, ..t };
            self.step(f, depth + 1)?;
            let ty = self.field(f, "type")?;
            if self.kind(f) != "Field"
                || self.role(f, "default").is_some()
                || s.node(node).data["using_field"] == true
                || s.node(node).data["subtype_field"] == true
                || !s.group(node, "attributes").is_empty()
            {
                return Err(self.gap(f, "The field needs a separate initialization proof."));
            }
            let zero = if self.kind(ty) == "PointerType" {
                Value::Pointer(None)
            } else if self.r.native_builtin(ty, "int") || self.r.native_builtin(ty, "rune") {
                Value::Int(0)
            } else if self.r.native_builtin(ty, "bool") {
                Value::Bool(false)
            } else if values::number(self.r, ty) {
                Value::PlainScalar
            } else if self.scalar_slice(ty, depth + 1)? {
                Value::EmptyRow
            } else if self.callback_type(ty, depth + 1)? {
                Value::Callback(Target::Nil)
            } else {
                return Err(self.gap(
                    ty,
                    "The record contains a field outside the checked pointer graph.",
                ));
            };
            for name in self.list(f, "names") {
                self.step(name, depth + 1)?;
                if self.text(name) == "_" || fields.insert(self.text(name).into(), zero).is_some() {
                    return Err(self.gap(name, "A positional record needs distinct named fields."));
                }
                order.push(name);
            }
        }
        if fields.is_empty() {
            return Err(self.gap(
                t,
                "A zero-sized object needs a separate address identity proof.",
            ));
        }
        self.nodes.order.insert(t, order);
        self.nodes.layouts.insert(t, fields);
        Ok(t)
    }
    pub(super) fn new_record(
        &mut self,
        at: Ref,
        ty: Ref,
        heap: bool,
        depth: usize,
    ) -> Result<usize> {
        let ty = self.unalias(ty, depth)?;
        let cell = if heap && values::number(self.r, ty) {
            Some(if self.r.native_builtin(ty, "int") {
                Value::Int(0)
            } else if self.r.native_builtin(ty, "bool") {
                Value::Bool(false)
            } else {
                Value::PlainScalar
            })
        } else {
            self.layout(ty, depth)?;
            None
        };
        let storage = if heap {
            match self.allocation_region(at, self.arenas.ambient)? {
                Some(region) => Storage::Arena(region),
                None => Storage::Heap,
            }
        } else {
            Storage::Local
        };
        let id = self.nodes.objects.len();
        self.nodes.objects.push(Object {
            ty,
            storage,
            live: true,
            fields: HashMap::new(),
            cell,
        });
        if heap {
            let what = if cell.is_some() { "scalar" } else { "record" };
            self.record(at, format!("Allocate {what} {}.", id + 1));
        }
        Ok(id)
    }
    pub(super) fn record_initializer(&mut self, at: Ref, ty: Ref, frame: &Frame, depth: usize) -> Result<Value> {
        let id = self.new_record(at, ty, false, depth + 1)?;
        let layout = self.nodes.objects[id].ty;
        let elems = self.list(at, "elems");
        let named = elems.first().is_some_and(|e| self.kind(*e) == "FieldValue");
        if !named && !elems.is_empty() && elems.len() != self.nodes.order[&layout].len() {
            return Err(self.gap(at, "The record initializer needs one value per field in declaration order."));
        }
        for (index, elem) in elems.into_iter().enumerate() {
            let (field, rhs) = if named {
                (self.field(elem,"field")?, self.field(elem,"value")?)
            } else {
                (self.nodes.order[&layout][index], elem)
            };
            if !matches!(self.kind(rhs),"Ident"|"Literal") || !self.inert_argument(rhs, frame) {
                return Err(self.gap(rhs,"This record initializer needs a separate evaluation-order proof."));
            }
            let value = self.expr(rhs, frame, depth + 1)?;
            self.write_record(elem, id, self.text(field).into(), value)?;
        }
        Ok(Value::LocalRecord(id))
    }

    // Copy the slots only. A copied slice still points to the same allocation.
    pub(super) fn copy_record(&mut self, at: Ref, src: usize, depth: usize) -> Result<Value> {
        self.record_pointer(at, Value::LocalRecord(src))?;
        let dst = self.new_record(at, self.nodes.objects[src].ty, false, depth + 1)?;
        for _ in 0..self.nodes.objects[src].fields.len() { self.step(at, depth + 1)?; }
        self.nodes.objects[dst].fields = self.nodes.objects[src].fields.clone();
        Ok(Value::LocalRecord(dst))
    }

    pub(super) fn load_cell(&self, at: Ref, ptr: Value) -> Result<Value> {
        let id = self.record_pointer(at, ptr)?;
        self.nodes.objects[id].cell.ok_or_else(|| self.gap(at,
            "Copying a whole record through its address needs a record-value proof."))
    }

    pub(super) fn store_cell(&mut self, at: Ref, ptr: Value, value: Value) -> Result<()> {
        let id = self.record_pointer(at, ptr)?;
        let next = match (self.nodes.objects[id].cell, value) {
            (Some(Value::Int(_)), Value::Int(_)) | (Some(Value::Bool(_)), Value::Bool(_)) => value,
            (Some(Value::PlainScalar), v) if v.plain_scalar() => Value::PlainScalar,
            _ => return Err(self.gap(at, "The pointee needs a compatible scalar storage contract.")),
        };
        self.nodes.objects[id].cell = Some(next);
        self.coverage.checked(at);
        Ok(())
    }

    pub(super) fn record_pointer(&self, at: Ref, value: Value) -> Result<usize> {
        match value {
            Value::Pointer(Some(id)) | Value::LocalRecord(id) => {
                if !self.record_live(id) {
                    return Err(Stop::Violation(Event::at(
                        self.r,
                        at,
                        format!(
                            "Access to {} {} after its storage lifetime ended.",
                            if self.nodes.objects[id].cell.is_some() { "scalar" } else { "record" },
                            id + 1
                        ),
                    )));
                }
                Ok(id)
            }
            Value::Pointer(None) => Err(Stop::Violation(Event::at(
                self.r,
                at,
                "A nil pointer is dereferenced to access a record field.",
            ))),
            _ => Err(self.gap(at, "The selected field needs a live record.")),
        }
    }
    pub(super) fn record_place(
        &mut self,
        at: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<(usize, String)> {
        let base = self.field(at, "expr")?;
        // p^.field and p.field select storage in the same object. Never turn
        // a standalone record-value copy into a second name for its source.
        let base = if self.kind(base) == "Deref" {
            self.field(base, "expr")?
        } else {
            base
        };
        let v = match (self.kind(base), frame.get(self.text(base))) {
            ("Ident", Some(Value::LocalRecord(id))) => Value::LocalRecord(*id),
            _ => self.expr(base, frame, depth + 1)?,
        };
        let id = self.record_pointer(at, v)?;
        let name = self.text(self.field(at, "field")?).to_owned();
        if !self.nodes.layouts.get(&self.nodes.objects[id].ty).is_some_and(|layout| layout.contains_key(&name)) {
            return Err(self.gap(
                at,
                "The selected field does not belong to the proved record layout.",
            ));
        }
        self.coverage.checked(at);
        Ok((id, name))
    }
    pub(super) fn fold_field(&self, id: usize, name: &str) -> Option<Value> {
        let obj = self.nodes.objects.get(id)?;
        self.nodes.layouts.get(&obj.ty)?.get(name)?;
        Some(self.read_record(id, name))
    }
    pub(super) fn read_record(&self, id: usize, name: &str) -> Value {
        let obj = &self.nodes.objects[id];
        obj.fields
            .get(name)
            .copied()
            .unwrap_or(self.nodes.layouts[&obj.ty][name])
    }
    pub(super) fn write_record(
        &mut self,
        at: Ref,
        id: usize,
        name: String,
        v: Value,
    ) -> Result<()> {
        let ty = self.nodes.objects[id].ty;
        // Store copies of headers and callback values. Replacing a field
        // neither retargets an earlier copy nor changes the backing's lifetime.
        let v = match (self.nodes.layouts[&ty].get(&name), v) {
            (Some(Value::PlainScalar), v) if v.plain_scalar() => Value::PlainScalar,
            (Some(Value::EmptyRow), Value::Pointer(None)) => Value::EmptyRow,
            (Some(Value::Callback(_)), Value::Pointer(None)) => Value::Callback(Target::Nil),
            (Some(Value::EmptyRow), Value::Slice { id, .. })
                if self.allocations[id].elements.flat() => v,
            (Some(Value::EmptyRow), Value::EmptyRow)
                | (Some(Value::Callback(_)), Value::Callback(_))
                | (Some(Value::Int(_)), Value::Int(_))
                | (Some(Value::Bool(_)), Value::Bool(_))
                | (Some(Value::Pointer(_)), Value::Pointer(_)) => v,
            _ => return Err(self.gap(
                at,
                "The value needs a different record field or conversion proof.",
            )),
        };
        self.nodes.objects[id].fields.insert(name, v);
        Ok(())
    }
    // A simultaneous permutation of direct fields on one stable local base.
    // Resolve every source and destination before performing any writes.
    pub(super) fn swap_fields(
        &mut self,
        lhs: &[Ref],
        rhs: &[Ref],
        frame: &Frame,
        depth: usize,
    ) -> Result<bool> {
        let ([a, b], [x, y]) = (lhs, rhs) else {
            return Ok(false);
        };
        let selector = |at: Ref| -> Option<(Ref, Ref)> {
            let e = self.role(at, "expr")?;
            (self.kind(at) == "Selector" && self.kind(e) == "Ident")
                .then_some((e, self.role(at, "field")?))
        };
        let (Some((base, k)), Some((base2, j)), Some((base3, r)), Some((base4, t))) =
            (selector(*a), selector(*b), selector(*x), selector(*y))
        else {
            return Ok(false);
        };
        if [base2, base3, base4]
            .iter()
            .any(|v| self.text(*v) != self.text(base))
            || self.text(k) != self.text(t)
            || self.text(j) != self.text(r)
        {
            return Ok(false);
        }
        let (id, left) = self.record_place(*a, frame, depth + 1)?;
        let (_, right) = self.record_place(*b, frame, depth + 1)?;
        let l = self.read_record(id, &left);
        let r = self.read_record(id, &right);
        self.write_record(*a, id, left, r)?;
        self.write_record(*b, id, right, l)?;
        Ok(true)
    }
    pub(super) fn record_live(&self, id: usize) -> bool {
        let obj = &self.nodes.objects[id];
        obj.live && !matches!(obj.storage, Storage::Arena(r) if !self.arenas.valid(r))
    }

    pub(super) fn free_record(&mut self, at: Ref, value: Value) -> Result<()> {
        let id = match value {
            Value::Pointer(None) => return Ok(()),
            Value::Pointer(Some(id)) => id,
            _ => return Err(self.gap(at, "Free needs the address of a known owning allocation.")),
        };
        match self.nodes.objects[id].storage {
            Storage::Arena(_) => {
                return Err(self.gap(
                    at,
                    "Individual free of an arena record needs its allocator's release contract.",
                ))
            }
            _ if self.arenas.ambient.is_some() => {
                return Err(self.gap(at, "This free needs a matching allocator."))
            }
            Storage::Local => {
                return Err(Stop::Violation(Event::at(
                    self.r,
                    at,
                    "Free attempts to release a stack record.",
                )))
            }
            Storage::Heap => {}
        }
        if !self.nodes.objects[id].live {
            return Err(Stop::Violation(Event::at(
                self.r,
                at,
                format!("{} {} is freed a second time.",
                    if self.nodes.objects[id].cell.is_some() { "Scalar" } else { "Record" }, id + 1),
            )));
        }
        // Edges carry identities, never ownership. This single write also
        // invalidates all inbound aliases without walking the graph.
        self.nodes.objects[id].live = false;
        let kind = if self.nodes.objects[id].cell.is_some() { "scalar" } else { "record" };
        self.record(at, format!("Free {kind} {}.", id + 1));
        Ok(())
    }

    pub(super) fn graph_operand(
        &mut self,
        mut at: Ref,
        frame: &Frame,
        mut depth: usize,
    ) -> Result<bool> {
        loop {
            self.step(at, depth)?;
            match self.kind(at) {
                "Ident" => {
                    return Ok(matches!(
                        frame.get(self.text(at)),
                        Some(Value::Pointer(_) | Value::LocalRecord(_))
                    ))
                }
                "Selector" | "Deref" | "Paren" => at = self.field(at, "expr")?,
                "Unary" if self.s(at).node(at.node).op == "&" => at = self.field(at, "expr")?,
                _ => return Ok(false),
            }
            depth += 1;
        }
    }

    pub(super) fn graph_loop(
        &mut self,
        at: Ref,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<Option<Value>> {
        let cond = self.field(at, "cond")?;
        if self.kind(cond) != "Binary"
            || !matches!(self.s(cond).node(cond.node).op.as_str(), "==" | "!=")
            || ["init", "post", "label"]
                .iter()
                .any(|k| self.role(at, k).is_some())
            || ![self.field(cond, "left")?, self.field(cond, "right")?]
                .into_iter()
                .any(|e| {
                    self.kind(e) == "Ident"
                        && matches!(frame.get(self.text(e)), Some(Value::Pointer(_)))
                })
        {
            return Err(self.gap(
                at,
                "This loop needs a verified traversal condition and update.",
            ));
        }
        let body = self.field(at, "body")?;
        loop {
            let value = self.expr(cond, frame, depth + 1)?;
            if !self.condition(value, cond)? {
                return Ok(None);
            }
            let result = self.block(body, frame, depth + 1)?;
            if result.is_some() {
                return Ok(result);
            }
        }
    }

    pub(super) fn expire_local(&mut self, id: usize) {
        self.nodes.objects[id].live = false;
    }
    fn observe_record(&mut self, call: Ref, id: usize) {
        match self.nodes.objects[id].storage {
            Storage::Heap if self.coverage.reclaimed.contains_key(&call) => {
                self.heap_cleanup.push((call, HeapOwner::Record(id)))
            }
            Storage::Arena(r) => self.observe_allocation(call, Some(r)),
            _ => {}
        }
    }

    pub(super) fn optional_record(&mut self, call: Ref, ty: Ref, depth: usize) -> Result<Value> {
        let success = self.decisions.next().ok_or(Stop::Branch(call))?;
        if !success {
            self.feasibility_gap.get_or_insert_with(|| Event::at(self.r, call,
                "Reaching this operation depends on allocation failure returning a nil record pointer. The allocator can terminate instead.")
                .with_context(self.r, self.r.sources[call.file].text(call.node), &self.calls, self.detailed));
            return Ok(Value::Pointer(None));
        }
        let id = self.new_record(call, ty, true, depth + 1)?;
        self.observe_record(call, id);
        Ok(Value::Pointer(Some(id)))
    }

    pub(super) fn checked_allocation(
        &mut self,
        at: Ref,
        call: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<Value> {
        if self.kind(call) == "Call"
            && self.role(call, "callee").is_some_and(|c| self.r.native_builtin(c, "make"))
        {
            let args = self.list(call, "args");
            if args.len() == 2 && self.map_type(args[0], depth + 1).is_none() {
                self.step(call, depth)?;
                let value = self.make_slice(call, &args, frame, depth, true)?;
                self.coverage.checked(call);
                return Ok(value);
            }
        }
        if self.kind(call) == "Call"
            && self
                .role(call, "callee")
                .is_some_and(|c| self.r.native_builtin(c, "new"))
        {
            if let [ty] = self.list(call, "args").as_slice() {
                // The only other continuation is a terminal panic.
                let id = self.new_record(at, *ty, true, depth + 1)?;
                self.observe_record(call, id);
                return Ok(Value::Pointer(Some(id)));
            }
        }
        Err(self.gap(
            at,
            "The optional result and its failure path need a separate contract.",
        ))
    }
}
