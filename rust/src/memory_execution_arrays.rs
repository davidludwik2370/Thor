//! A fixed local has an address for the lifetime of the binding. Copying its
//! contents and taking a slice must therefore have different abstract effects.
use super::*;

struct Contents {
    len: usize,
    entries: BTreeMap<usize, Value>,
}

impl Execution<'_, '_> {
    // Limit this path to addressable int slots and inert scalar operands.
    // In particular, even on an allocation-failure path with length zero,
    // a bounds trap must not hide an unexamined call or a stale sibling.
    pub(super) fn integer_slot(&self, at: Ref, frame: &Frame) -> bool {
        if self.kind(at) != "Index" { return false; }
        let Some(base) = self.role(at, "expr") else { return false };
        self.kind(base) == "Ident"
            && matches!(frame.get(self.text(base)),
                Some(Value::Fixed(id) | Value::Slice { id, .. } | Value::Buffer { id, .. })
                    if self.allocations[*id].elements == values::Elements::Integers)
            && self.role(at, "index").and_then(|n| self.stable_integer(n, frame)).is_some()
    }

    pub(super) fn parallel_integers(
        &mut self, lhs: &[Ref], rhs: &[Ref], frame: &Frame, depth: usize,
    ) -> Result<bool> {
        if !lhs.iter().all(|&at| self.integer_slot(at, frame))
            || !rhs.iter().all(|&at| self.stable_integer(at, frame).is_some()
                || self.integer_slot(at, frame)) {
            return Ok(false);
        }
        // The reviewed backend forms all destinations, then all values
        // in source order and only then commits stores. We know these
        // operands have no calls, conversions, or mutations. With no
        // backend order evidence retain the competing-stop check.
        let ordered = self.coverage.ordered_slots;
        let mut destinations = HashSet::new();
        let mut writes = Vec::with_capacity(lhs.len());
        let mut trap = false;
        let mut violation = None;
        for &dest in lhs {
            self.step(dest, depth)?;
            let location = self.index(dest, frame, depth + 1).and_then(|location| {
                let slot = location.ok_or_else(|| self.gap(dest, "Unknown integer destination."))?;
                self.require_writable(dest, slot.0)?;
                Ok(slot)
            });
            match location {
                Ok(slot) => {
                    if !destinations.insert(slot) {
                        return Err(self.gap(dest, "Two simultaneous writes refer to the same integer slot."));
                    }
                    self.coverage.checked(dest);
                    writes.push((slot, 0));
                }
                Err(Stop::Trap(_)) if !ordered => trap = true,
                // Even when addresses are formed in order, a write to
                // ended storage may be preempted by a later checked trap.
                Err(e @ Stop::Violation(_)) => { violation.get_or_insert(e); }
                Err(Stop::Trap(_)) if violation.is_some() => return Err(self.gap(dest,
                    "A bounds trap may preempt a write to ended storage. Separate the destinations.")),
                Err(e) => return Err(e),
            }
        }
        for (i, &src) in rhs.iter().enumerate() {
            match self.integer(src, frame, depth + 1) {
                Ok(n) if !trap && violation.is_none() => writes[i].1 = n,
                Ok(_) => {}
                Err(Stop::Trap(_)) if !ordered => trap = true,
                // A pending invalid destination prevents certifying this
                // path, but a later read cannot witness a fault either.
                Err(Stop::Trap(_)) if violation.is_some() => return Err(self.gap(src,
                    "A bounds trap may preempt a write to ended storage. Separate the operands.")),
                Err(e @ Stop::Violation(_)) if !ordered => { violation.get_or_insert(e); }
                Err(e) => return Err(e),
            }
        }
        if let Some(e) = violation {
            if trap {
                return Err(self.gap(lhs[0], "A bounds trap may precede an invalid access in this simultaneous assignment. Evaluate the operands separately."));
            }
            return Err(e);
        }
        if trap { return Err(Stop::Trap(None)); }
        for ((id, offset), n) in writes {
            self.allocations[id].entries.insert(offset, Value::Int(n));
        }
        Ok(true)
    }

    // Both operands must be independent integer slots with inert subscripts.
    // Check each once, even if the first stops. A bounds trap precludes
    // later statements but cannot preclude an unordered sibling's read.
    pub(super) fn integer_reads(
        &mut self, at: Ref, lhs: Ref, rhs: Ref, frame: &Frame, depth: usize,
    ) -> Result<(Value, Value)> {
        let left = self.expr(lhs, frame, depth);
        let right = self.expr(rhs, frame, depth);
        match (left, right) {
            (Err(Stop::Trap(_)), Err(Stop::Violation(_)))
            | (Err(Stop::Violation(_)), Err(Stop::Trap(_))) => Err(self.gap(at,
                "One operand hits a bounds trap. The other reads released storage. Vet cannot establish which happens first. Evaluate the operands in separate statements and keep storage live through the read.")),
            (Err(Stop::Trap(_)), Err(Stop::Trap(_))) => Err(Stop::Trap(None)),
            (Err(e @ (Stop::Gap(_) | Stop::Branch(_))), _)
            | (_, Err(e @ (Stop::Gap(_) | Stop::Branch(_)))) => Err(e),
            (Err(e), _) | (_, Err(e)) => Err(e),
            (Ok(x), Ok(y)) => Ok((x, y)),
        }
    }

    pub(super) fn known_slot(&self, at: Ref, frame: &Frame) -> bool {
        self.stable_slot(at, frame).is_some()
    }

    // Only direct integer bindings or literals. Looking up the place
    // cannot execute a call, trap, or depend on an earlier sibling store.
    pub(super) fn stable_slot(&self, at: Ref, frame: &Frame) -> Option<usize> {
        let base = self.role(at, "expr")?;
        let index = self.role(at, "index")?;
        if self.kind(base) != "Ident" { return None; }
        let len = match frame.get(self.text(base)) {
            Some(Value::Fixed(id)) => self.allocations[*id].len,
            Some(Value::Slice { len, .. }) => *len,
            Some(&v) => self.callbacks.window(v)?.len,
            _ => return None,
        };
        self.sequence_offset(at, self.stable_integer(index, frame)?, len).ok().filter(|&n| n < len)
    }

    pub(super) fn stable_integer(&self, index: Ref, frame: &Frame) -> Option<i32> {
        match self.kind(index) {
            "Ident" => match frame.get(self.text(index)) {
                Some(Value::Int(n)) => Some(*n),
                _ => None,
            },
            "Literal" | "Unary" => self.text(index).parse().ok(),
            _ => None,
        }
    }

    // The only possible effect of these projections is a bounds trap
    // (including after a failed allocation). Check bounds in expr, after
    // verifying that a trap cannot conceal another operand's effects.
    pub(super) fn direct_view(&self, at: Ref, frame: &Frame) -> bool {
        if self.kind(at) != "Slice" || self.text(at).contains("..") { return false; }
        let Some(base) = self.role(at, "expr") else { return false };
        if self.kind(base) != "Ident" { return false; }
        let id = match frame.get(self.text(base)) {
            Some(Value::Fixed(id) | Value::Slice { id, .. } | Value::Buffer { id, .. }) => *id,
            _ => return false,
        };
        !self.released(id) && ["low", "high"].iter().all(|key|
            self.role(at, key).is_none_or(|i| self.stable_integer(i, frame).is_some()))
    }

    pub(super) fn store_plain(&mut self, id: usize, index: usize, value: Value) {
        // A narrow integer can be recovered after an explicit conversion
        // to int. Keep it opaque to ordinary arithmetic at its native width.
        // A write via any view replaces the previous fact, even if unknown.
        let site = self.allocations[id].site;
        let exact = (|| {
            let Value::Int(n) = value else { return None };
            if self.kind(site) != "Call" { return None; }
            let ty = *self.list(site, "args").first()?;
            let elem = self.role(ty, "elem")?;
            let fits = match self.text(elem) {
                "i8" => i8::try_from(n).is_ok(),
                "i16" => i16::try_from(n).is_ok(),
                "i32" => true,
                "u16" => u16::try_from(n).is_ok(),
                "u32" => n >= 0,
                _ => false,
            };
            (fits && self.r.native_builtin(elem, self.text(elem))).then_some(n)
        })();
        let entries = &mut self.allocations[id].entries;
        if let Some(n) = exact {
            entries.insert(index, Value::Int(n));
        } else {
            entries.remove(&index);
        }
    }

    pub(super) fn element_value(&self, at: Ref, id: usize, index: usize) -> Result<Value> {
        self.live(at, id)?;
        let alloc = &self.allocations[id];
        let zero = match alloc.elements {
            values::Elements::Records(_) => return Err(self.gap(at, "A record element needs an explicit value copy or field selection.")),
            values::Elements::Integers => Value::Int(0),
            values::Elements::Bytes => Value::Byte(Some(0)),
            // Width-sensitive arithmetic needs its own rules. Only an
            // established integer widening can use the stored number.
            values::Elements::Plain => return Ok(Value::PlainScalar),
            values::Elements::Strings => Value::Text,
            values::Elements::Pointers => Value::Pointer(None),
            values::Elements::Slices | values::Elements::DynamicRows => Value::EmptyRow,
        };
        Ok(alloc.entries.get(&index).copied().unwrap_or(zero))
    }

    // The range fixes the extent once. A value binding reads a copy at
    // iteration entry; a reference must reload the slot on each use.
    pub(super) fn sequence_range(
        &mut self,
        at: Ref,
        range: Ref,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<Flow> {
        let Value::Slice { id, start, len } = self.sequence_value(range, frame, depth)? else {
            return Err(self.gap(range, "The iterated storage has no fixed extent."));
        };
        let mut names = self.list(at, "names");
        let reverse = self.s(at).node(at.node).op == "reverse";
        if self.allocations[id].elements == values::Elements::DynamicRows
            || !(1..=2).contains(&names.len())
            || !reverse && !self.s(at).node(at.node).op.is_empty()
            || ["value_type", "index_type", "init", "label"]
                .iter()
                .any(|key| self.role(at, key).is_some())
        {
            return Err(self.gap(
                range,
                "The loop needs a proof of its bindings and element ownership.",
            ));
        }
        let by_ref = self.kind(names[0]) == "Unary" && self.s(at).node(names[0].node).op == "&";
        if by_ref {
            names[0] = self.field(names[0], "expr")?;
        }
        if names
            .iter()
            .any(|n| self.kind(*n) != "Ident" || frame.contains_key(self.text(*n)))
        {
            return Err(self.gap(at, "The loop needs distinct local bindings."));
        }
        let body = self.field(at, "body")?;
        let mut result = Flow::Next;
        for step in 0..len {
            self.step(at, depth)?;
            let i = if reverse { len - step - 1 } else { step };
            if self.text(names[0]) != "_" {
                let v = if by_ref {
                    Value::ElementSlot(id, start + i)
                } else {
                    self.element_value(range, id, start + i)?
                };
                frame.insert(self.text(names[0]).into(), v);
            }
            if let Some(&n) = names.get(1).filter(|n| self.text(**n) != "_") {
                let index = i32::try_from(i)
                    .map_err(|_| self.gap(n, "The index exceeds the concrete integer range."))?;
                frame.insert(self.text(n).into(), Value::Int(index));
            }
            if let Some(exit) = self.block(body, frame, depth + 1)?.loop_exit() {
                result = exit;
                break;
            }
            if !matches!(frame.get(self.text(range)),
                Some(Value::Fixed(s)) if *s==id)
                && !matches!(frame.get(self.text(range)),Some(Value::Slice {id:s, start:b, len:n}) if (*s,*b,*n)==(id,start,len))
            {
                return Err(self.gap(range, "The iterated slice changed identity or extent."));
            }
        }
        for n in names {
            frame.remove(self.text(n));
        }
        Ok(result)
    }

    fn fixed_length(&self, ty: Ref) -> Option<usize> {
        if self.kind(ty) != "ArrayType"
            || !self.s(ty).node(ty.node).op.is_empty()
            || !self.r.native_builtin(self.role(ty, "elem")?, "int")
        {
            return None;
        }
        let n = self.role(ty, "len")?;
        if self.kind(n) != "Literal" {
            return None;
        }
        usize::try_from(self.text(n).parse::<i32>().ok()?).ok()
    }

    // Restrict inferred arrays to ordinary integer literals. A typed element
    // can choose a narrower type, a conversion or a different operator.
    fn array_contents(
        &mut self,
        at: Ref,
        expected: Option<usize>,
        allow_slice: bool,
        frame: &Frame,
        depth: usize,
    ) -> Result<Option<Contents>> {
        if self.kind(at) == "Ident" {
            let Some(&Value::Fixed(id)) = frame.get(self.text(at)) else {
                return Ok(None);
            };
            if self.allocations[id].elements != values::Elements::Integers {
                return Ok(None);
            }
            self.live(at, id)?;
            // Copy sparse entries only. The default element is always zero.
            for _ in 0..self.allocations[id].entries.len() {
                self.step(at, depth)?;
            }
            let src = &self.allocations[id];
            return Ok(Some(Contents {
                len: src.len,
                entries: src.entries.clone(),
            }));
        }
        if self.kind(at) != "Compound" {
            return Ok(None);
        }
        let src = &self.r.sources[at.file];
        let elems = src.group(at.node, "elems");
        let len = if let Some(ty) = self.role(at, "type") {
            if let Some(n) = self.fixed_length(ty) {
                n
            } else if self.kind(ty) == "ArrayType" && self.s(ty).node(ty.node).op.is_empty()
                && self.role(ty, "elem").is_some_and(|e| self.r.native_builtin(e, "int"))
                && self.role(ty, "len").map_or(allow_slice, |len| self.text(len) == "?") {
                elems.len()
            } else {
                return Ok(None);
            }
        } else if allow_slice && self.text(at).starts_with('{') {
            // The declaration has supplied and validated the []int type.
            elems.len()
        } else if src.thor && self.text(at).starts_with('[') && self.text(at).ends_with(']') {
            elems.len()
        } else if let Some(n) = expected {
            n
        } else {
            return Ok(None);
        };
        if elems.len() > len || expected.is_some_and(|n| n != len) {
            return Ok(None);
        }
        let mut entries = BTreeMap::new();
        for (index, &node) in elems.iter().enumerate() {
            let e = Ref { node, ..at };
            let literal = match self.kind(e) {
                "Unary" if matches!(src.node(node).op.as_str(), "+" | "-") => {
                    self.field(e, "expr")?
                }
                _ => e,
            };
            // Explicit []int fixes the element type. A runtime local
            // can supply its value but cannot justify static storage.
            let local = allow_slice && !self.static_slices.contains(&at)
                && self.kind(e) == "Ident"
                && matches!(frame.get(self.text(e)), Some(Value::Int(_) | Value::IntLocal(_)));
            if !local && (self.kind(literal) != "Literal" || src.node(literal.node).op != "integer") {
                return Err(self.gap(
                    e,
                    "An array element needs a verified integer value and initialization order.",
                ));
            }
            let n = self.integer(e, frame, depth + 1)?;
            if n != 0 {
                entries.insert(index, Value::Int(n));
            }
        }
        Ok(Some(Contents { len, entries }))
    }

    pub(super) fn is_static_backing(&self, id: usize) -> bool {
        self.static_backings.get(&self.allocations[id].site) == Some(&id)
    }

    pub(super) fn require_writable(&self, at: Ref, id: usize) -> Result<()> {
        if self.is_static_backing(id) {
            return Err(Stop::Violation(Event::at(self.r, at,
                "Cannot write through a view of read-only static slice data.")));
        }
        Ok(())
    }

    // Fixed outer arrays own local header slots only. A copy has different
    // slots with the same inner allocation identities and view offsets.
    fn fixed_rows(
        &mut self, at: Ref, ty: Option<Ref>, init: Option<Ref>, frame: &Frame, depth: usize,
    ) -> Result<Option<Value>> {
        let literal = init.filter(|v| self.kind(*v) == "Compound");
        let explicit = ty.or_else(|| literal.and_then(|v| self.role(v, "type")));
        let expected = if let Some(t) = explicit {
            if self.kind(t) != "ArrayType" || !self.s(t).node(t.node).op.is_empty()
                || !self.role(t, "elem").is_some_and(|e|
                    values::slice_rows(self.r, e) == Some(values::Elements::Integers))
            {
                return Ok(None);
            }
            let Some(n) = self.role(t, "len") else { return Ok(None) };
            let length = if self.text(n) == "?" {
                literal.map(|v| self.s(v).group(v.node, "elems").len())
            } else {
                (self.kind(n) == "Literal").then(|| self.text(n).parse::<i32>().ok()
                    .and_then(|n| usize::try_from(n).ok())).flatten()
            };
            let Some(len) = length else { return Ok(None) };
            Some(len)
        } else {
            None
        };
        let mut entries = BTreeMap::new();
        let len = match init {
            Some(v) if self.kind(v) == "Ident" => {
                let Some(&Value::Fixed(id)) = frame.get(self.text(v)) else { return Ok(None) };
                if self.allocations[id].elements != values::Elements::Slices {
                    return Ok(None);
                }
                self.live(v, id)?;
                let len = self.allocations[id].len;
                if expected.is_some_and(|n| n != len) {
                    return Err(self.gap(v, "The copied array must preserve the number of row headers."));
                }
                for _ in 0..self.allocations[id].entries.len() { self.step(v, depth + 1)?; }
                entries = self.allocations[id].entries.clone();
                len
            }
            _ => {
                let Some(len) = expected else { return Ok(None) };
                if let Some(v) = init {
                    if literal.is_none() { return Ok(None); }
                    let elems = self.list(v, "elems");
                    self.check_view_operands(&elems, frame, depth)?;
                    for (i, e) in elems.into_iter().enumerate() {
                        if i >= len { return Err(self.gap(e, "Too many row headers.")); }
                        let val = self.expr(e, frame, depth + 1)?;
                        match val {
                            Value::EmptyRow | Value::Pointer(None) => {}
                            Value::Slice { id, .. } if self.allocations[id].elements == values::Elements::Integers => {
                                entries.insert(i, val);
                            }
                            _ => return Err(self.gap(e, "The row needs a plain slice header.")),
                        }
                    }
                    self.coverage.checked(v);
                }
                len
            }
        };
        let id = self.allocations.len();
        self.allocations.push(Allocation {
            site: at, region: None, local: true, len, freed: false,
            entries, elements: values::Elements::Slices,
        });
        self.record(at, format!("Create local row array '{}' (storage {}).", self.text(at), id + 1));
        Ok(Some(Value::Fixed(id)))
    }

    pub(super) fn fixed_local(
        &mut self,
        at: Ref,
        ty: Option<Ref>,
        init: Option<Ref>,
        frame: &Frame,
        depth: usize,
    ) -> Result<Option<Value>> {
        if let Some(v) = init {
            if let Some(id) = self.record_array_base(v, frame).and_then(|v| match v {
                Value::Fixed(id) => Some(id), _ => None,
            }) {
                return self.copy_record_array(v, id, depth + 1).map(Some);
            }
            if self.kind(v) == "Compound" {
                if let Some(t) = ty.or_else(|| self.role(v, "type")) {
                    if let Some(elem) = self.record_elements(t, true, depth + 1)? {
                        return self.record_array_literal(v, t, elem, frame, depth + 1).map(Some);
                    }
                }
            }
        }
        if let Some(rows) = self.fixed_rows(at, ty, init, frame, depth)? {
            return Ok(Some(rows));
        }
        // Track fixed flat storage even when values cannot be interpreted as
        // host integers. A copy gets a fresh identity. A view shares the old one.
        let mut plain_len = None;
        if let Some(t) = ty.or_else(|| init.and_then(|v| self.role(v,"type"))) {
            if self.flat_elements(t, depth)? == Some(values::Elements::Plain) {
                plain_len = self.role(t,"len").filter(|n| self.kind(*n)=="Literal")
                    .and_then(|n| self.text(n).parse::<i32>().ok())
                    .and_then(|n| usize::try_from(n).ok());
            }
        }
        if let Some(v) = init.filter(|v| self.kind(*v) == "Ident") {
            if let Some(&Value::Fixed(id)) = frame.get(self.text(v)) {
                if self.allocations[id].elements == values::Elements::Plain {
                    self.live(v, id)?;
                    let len = self.allocations[id].len;
                    if ty.is_some() && plain_len != Some(len) { return Ok(None); }
                    plain_len = Some(len);
                } else if plain_len.is_some() { return Ok(None); }
            } else { return Ok(None); }
        }
        if let Some(len) = plain_len {
            if let Some(v) = init {
                if self.kind(v) == "Compound" {
                    for elem in self.list(v, "elems") {
                        if !matches!(self.kind(elem), "Literal" | "Ident") ||
                            !self.expr(elem, frame, depth+1)?.plain_scalar() {return Ok(None);}
                    }
                } else if self.kind(v) != "Ident" {return Ok(None);}
            }
            let id = self.allocations.len();
            self.allocations.push(Allocation {
                site: at, region: None, local: true, len, freed: false,
                entries: BTreeMap::new(), elements: values::Elements::Plain,
            });
            self.record(at, format!("Create local array '{}' (storage {}).", self.text(at), id + 1));
            return Ok(Some(Value::Fixed(id)));
        }
        let expected = ty.and_then(|t| self.fixed_length(t));
        let int_slice = |t| self.kind(t) == "ArrayType"
            && self.s(t).node(t.node).op.is_empty()
            && self.role(t, "len").is_none()
            && self.role(t, "elem").is_some_and(|e| self.r.native_builtin(e, "int"));
        let slice_literal = init.is_some_and(|v| {
            if self.kind(v) != "Compound" { return false; }
            match (ty, self.role(v, "type")) {
                (None, Some(t)) => int_slice(t),
                (Some(t), None) => int_slice(t) && self.text(v).starts_with('{'),
                (Some(t), Some(rhs)) => int_slice(t) && int_slice(rhs),
                _ => false,
            }
        });
        if ty.is_some() && expected.is_none() && !slice_literal {
            return Ok(None);
        }
        let permanent = slice_literal && init.is_some_and(|v| self.static_slices.contains(&v));
        if permanent {
            if let Some(&id) = self.static_backings.get(&at) {
                return Ok(Some(Value::Slice { id, start: 0, len: self.allocations[id].len }));
            }
        }
        let value = if let Some(v) = init {
            let Some(data) = self.array_contents(v, expected, slice_literal, frame, depth)? else {
                return Ok(None);
            };
            if expected.is_some_and(|len| len != data.len) {
                return Err(self.gap(v, "The fixed array needs a length-preserving copy."));
            }
            self.coverage.checked(v);
            data
        } else if let Some(len) = expected {
            Contents {
                len,
                entries: BTreeMap::new(),
            }
        } else {
            return Ok(None);
        };
        if slice_literal && value.len == 0 { return Ok(Some(Value::EmptyRow)); }
        let id = self.allocations.len();
        self.allocations.push(Allocation {
            site: at,
            region: None,
            local: true,
            len: value.len,
            freed: false,
            entries: value.entries,
            elements: values::Elements::Integers,
        });
        if permanent {
            self.static_backings.insert(at, id);
            self.record(at, format!("Use static slice data for '{}' (storage {}).", self.text(at), id + 1));
        } else {
            self.record(at, format!("Create local array '{}' (storage {}).", self.text(at), id + 1));
        }
        Ok(Some(if slice_literal {
            Value::Slice { id, start: 0, len: value.len }
        } else {
            Value::Fixed(id)
        }))
    }

    pub(super) fn replace_fixed(
        &mut self,
        dst: usize,
        rhs: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<()> {
        let len = self.allocations[dst].len;
        if matches!(self.allocations[dst].elements, values::Elements::Records(_)) {
            return Err(self.gap(rhs, "Whole-array replacement needs a proof for outstanding record addresses."));
        }
        if self.allocations[dst].elements == values::Elements::Slices {
            if let Some(&Value::Fixed(src)) = frame.get(self.text(rhs)).filter(|_| self.kind(rhs) == "Ident") {
                if self.allocations[src].elements == values::Elements::Slices && self.allocations[src].len == len {
                    self.live(rhs, src)?;
                    self.live(rhs, dst)?;
                    for _ in 0..self.allocations[src].entries.len() { self.step(rhs, depth)?; }
                    self.allocations[dst].entries = self.allocations[src].entries.clone();
                    return Ok(());
                }
            }
            return Err(self.gap(rhs, "Replacing the row headers requires a compatible array."));
        }
        if self.allocations[dst].elements == values::Elements::Plain {
            if let Some(&Value::Fixed(src)) = frame.get(self.text(rhs)).filter(|_| self.kind(rhs) == "Ident") {
                if self.allocations[src].elements == values::Elements::Plain && self.allocations[src].len == len {
                    self.live(rhs, src)?;
                    self.live(rhs, dst)?;
                    return Ok(());
                }
            }
            return Err(self.gap(rhs, "The fixed array update needs a compatible scalar source."));
        }
        let Some(data) = self
            .array_contents(rhs, Some(len), false, frame, depth)?
            .filter(|v| v.len == len)
        else {
            return Err(self.gap(
                rhs,
                "Vet needs the complete contents of the fixed array being assigned.",
            ));
        };
        self.live(rhs, dst)?;
        self.allocations[dst].entries = data.entries;
        self.coverage.checked(rhs);
        Ok(())
    }

    pub(super) fn is_slice_clone(&self, target: Ref) -> bool {
        self.text(target).rsplit('.').next() == Some("clone")
            && self.r.library_member(target, "core:slice").as_deref() == Some("clone")
    }

    pub(super) fn clone_slice(
        &mut self, at: Ref, args: &[Ref], frame: &Frame, depth: usize, failure_panics: bool,
    ) -> Result<Value> {
        if self.read_only || self.s(at).node(at.node).spans.contains_key("ellipsis") {
            return Err(self.gap(at, "Clone requires a single slice in an ordered expression."));
        }
        let (source, allocator) = match args {
            [a] => (*a, None),
            [alloc, a] if self.kind(*a) == "FieldValue" && self.kind(*alloc) == "FieldValue"
                && self.argument_for(*alloc, "allocator").is_some() => (*a, Some(*alloc)),
            [a, alloc] => (*a, Some(*alloc)),
            _ => return Err(self.gap(at, "Cannot resolve the slice and allocator arguments.")),
        };
        let arg = self.argument_for(source, "a")
            .ok_or_else(|| self.gap(source, "Cannot identify the slice to clone."))?;
        let region = self.slice_region(at, allocator, frame)?;
        // Select the destination generation independently of the source.
        // A computed source could change or destroy the selected region.
        if self.kind(arg) != "Ident" && !(self.kind(arg) == "Slice"
            && (region.is_none() || self.stable_view(arg, frame, depth + 1)?)) {
            return Err(self.gap(arg, "Clone needs a direct slice or a view with stable bounds."));
        }
        let Value::Slice { id, start, len } = self.expr(arg, frame, depth + 1)? else {
            return Err(self.gap(arg, "Clone requires a slice with known backing storage."));
        };
        let elements = self.allocations[id].elements;
        if len > 1_000_000 {
            return Err(self.gap(arg, "Clone requires a bounded slice."));
        }
        self.live(arg, id)?;
        self.uses_runtime = true;
        let result = self.allocate_slice(at, len as i32, elements, region, failure_panics)?;
        if let Value::Slice { id: copy, len: count, .. } = result {
            self.copy_slots(at, (copy, 0), (id, start), count, depth)?;
        }
        Ok(result)
    }

    // The builtin has memmove semantics. Walk backwards for an overlapping
    // right shift. Charge each element before touching it, even on sparse
    // storage, so large copies fall back to the structural proof.
    pub(super) fn copy_slice(&mut self, at:Ref, dst:Ref, src:Ref, frame:&Frame, depth:usize) -> Result<Value> {
        for arg in [dst,src] {
            if self.kind(arg)!="Ident" && !self.stable_view(arg,frame,depth+1)? {
                return Err(self.gap(arg,"Copy needs slice arguments with independently checked bounds and effects."));
            }
        }
        let dest=self.sequence_value(dst,frame,depth+1)?;
        let source=self.sequence_value(src,frame,depth+1)?;
        let (Value::Slice{id:to,start:d,len:m},Value::Slice{id:from,start:s,len:n})=(dest,source) else {
            return Err(self.gap(at,"Copy needs two known slice headers."));
        };
        let count=m.min(n);
        if count>0 {
            self.live(dst,to)?;
            self.live(src,from)?;
            self.require_writable(dst,to)?;
        }
        self.copy_slots(at, (to, d), (from, s), count, depth)?;
        Ok(Value::Int(count as i32))
    }

    // Copy slot values, never the allocations named by slice headers.
    // Missing slots are zero values and must also replace old headers.
    fn copy_slots(
        &mut self, at: Ref, (to, d): (usize, usize), (from, s): (usize, usize),
        count: usize, depth: usize,
    ) -> Result<()> {
        let elements = self.allocations[from].elements;
        if self.allocations[to].elements != elements {
            return Err(self.gap(at, "Copy needs compatible element layouts with known alias semantics."));
        }
        for i in 0..count {
            self.step(at,depth)?;
            let offset=if to==from && d>s {count-1-i} else {i};
            let value=self.allocations[from].entries.get(&(s+offset)).copied();
            // A record is an inline value. Give its fields distinct slots,
            // preserving the identity of any pointers and slice backings.
            // Existing record destinations can have outstanding addresses.
            use values::Elements::*;
            let value = match elements {
                Records(_) => {
                    if self.allocations[to].entries.contains_key(&(d + offset)) {
                        return Err(self.gap(at, "Replacing an initialized record needs a field-address proof."));
                    }
                    match value {
                        Some(Value::LocalRecord(id)) => Some(self.copy_record(at, id, depth + 1)?),
                        None => None,
                        _ => return Err(self.gap(at, "Cannot establish the record slot's layout.")),
                    }
                }
                Integers | Bytes | Plain | Strings | Pointers | Slices | DynamicRows => value,
            };
            let entries=&mut self.allocations[to].entries;
            if let Some(v)=value {entries.insert(d+offset,v);} else {entries.remove(&(d+offset));}
        }
        Ok(())
    }

    // Only project an array to its storage when indexing, slicing or reading
    // the length. A general array-valued expression needs value-copy semantics.
    pub(super) fn sequence_value(&mut self, at: Ref, frame: &Frame, depth: usize) -> Result<Value> {
        if self.kind(at) == "Ident" {
            if let Some(&Value::Buffer{id,len,..})=frame.get(self.text(at)){
                self.step(at,depth)?;
                self.coverage.checked(at);
                return Ok(Value::Slice{id,start:0,len});
            }
            if let Some(&Value::Fixed(id)) = frame.get(self.text(at)) {
                self.step(at, depth)?;
                self.live(at, id)?;
                self.coverage.checked(at);
                return Ok(Value::Slice {
                    id,
                    start: 0,
                    len: self.allocations[id].len,
                });
            }
        }
        self.expr(at, frame, depth)
    }
}
