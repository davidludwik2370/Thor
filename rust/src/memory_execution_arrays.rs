//! A fixed local has an address for the lifetime of the binding. Copying its
//! contents and taking a slice must therefore have different abstract effects.
use super::*;

struct Contents {
    len: usize,
    entries: BTreeMap<usize, Value>,
}

impl Execution<'_, '_> {
    // Two reads can be checked in either order when neither subscript can
    // trap or run user code. In particular a checked bounds trap must not
    // hide a possible bad read of the other operand, or vice versa.
    pub(super) fn plain_integer_read(&self, at: Ref, frame: &Frame) -> bool {
        if self.kind(at) != "Index" {
            return false;
        }
        let (Some(base), Some(index)) = (self.role(at, "expr"), self.role(at, "index")) else {
            return false;
        };
        if self.kind(base) != "Ident" {
            return false;
        }
        let len = match frame.get(self.text(base)) {
            Some(Value::Fixed(id)) => self.allocations[*id].len,
            Some(Value::Slice { id, len, .. })
                if self.allocations[*id].elements == values::Elements::Integers =>
            {
                *len
            }
            _ => return false,
        };
        let value = match self.kind(index) {
            "Ident" => match frame.get(self.text(index)) {
                Some(Value::Int(n)) => *n,
                _ => return false,
            },
            "Literal" | "Unary" => {
                let Ok(n) = self.text(index).parse::<i32>() else {
                    return false;
                };
                n
            }
            _ => return false,
        };
        self.sequence_offset(at, value, len).is_ok_and(|n| n < len)
    }

    pub(super) fn element_value(&self, at: Ref, id: usize, index: usize) -> Result<Value> {
        self.live(at, id)?;
        let alloc = &self.allocations[id];
        let zero = match alloc.elements {
            values::Elements::Integers => Value::Int(0),
            values::Elements::Bytes => Value::Byte(Some(0)),
            values::Elements::Plain => Value::PlainScalar,
            values::Elements::Strings => Value::Text,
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
    ) -> Result<Option<Value>> {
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
        let mut result = None;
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
            result = self.block(body, frame, depth + 1)?;
            if result.is_some() {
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

    pub(super) fn fixed_local(
        &mut self,
        at: Ref,
        ty: Option<Ref>,
        init: Option<Ref>,
        frame: &Frame,
        depth: usize,
    ) -> Result<Option<Value>> {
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

    // The builtin has memmove semantics. Walk backwards for an overlapping
    // right shift. Charge each element before touching it, even on sparse
    // storage, so large copies fall back to the structural proof.
    pub(super) fn copy_integers(&mut self, at:Ref, dst:Ref, src:Ref, frame:&Frame, depth:usize) -> Result<Value> {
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
        if [to,from].iter().any(|&id|self.allocations[id].elements!=values::Elements::Integers) {
            return Err(self.gap(at,"Copying reference elements requires a proof of the resulting aliases."));
        }
        let count=m.min(n);
        if count>0 {
            self.live(dst,to)?;
            self.live(src,from)?;
            self.require_writable(dst,to)?;
        }
        for i in 0..count {
            self.step(at,depth)?;
            let offset=if to==from && d>s {count-1-i} else {i};
            let value=self.allocations[from].entries.get(&(s+offset)).copied();
            let entries=&mut self.allocations[to].entries;
            if let Some(v)=value {entries.insert(d+offset,v);} else {entries.remove(&(d+offset));}
        }
        Ok(Value::Int(count as i32))
    }

    // Only project an array to its storage when indexing, slicing or reading
    // the length. A general array-valued expression needs value-copy semantics.
    pub(super) fn sequence_value(&mut self, at: Ref, frame: &Frame, depth: usize) -> Result<Value> {
        if self.kind(at) == "Ident" {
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
