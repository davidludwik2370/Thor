//! Growing a row does not move the outer header array. Keep old row views
//! separate from the current header and never assume append succeeded.
use super::*;
pub(super) struct Row {
    pub(super) region: arenas::Region,
    pub(super) maximum: usize,
    pub(super) superseded: bool,
}
impl Execution<'_, '_> {
    pub(super) fn row_live(&self, at: Ref, id: usize) -> Result<()> {
        let row = &self.growing_rows[id];
        if !self.arenas.valid(row.region) {
            Err(self.gap(at,"This row's arena lifetime ended. Whether a nonempty allocation was accessed depends on earlier growth."))
        } else if row.superseded {
            Err(self.gap(at,"The row was appended to after this view was taken. Growth may have relocated its backing."))
        } else {
            Ok(())
        }
    }
    pub(super) fn append_row(
        &mut self,
        at: Ref,
        args: &[Ref],
        frame: &Frame,
        depth: usize,
    ) -> Result<Value> {
        let [addr, val] = args else {
            return Err(self.gap(
                at,
                "Appending multiple or spread values needs a separate buffer contract.",
            ));
        };
        let idx = self.field(*addr, "expr")?;
        if self.kind(*addr) != "Unary"
            || self.s(at).node(addr.node).op != "&"
            || self.kind(idx) != "Index"
            || !matches!(self.kind(*val), "Literal" | "Ident")
            || !self
                .s(at)
                .node(at.node)
                .parent
                .is_some_and(|p| self.s(at).node(p).kind == "ExpressionStatement")
        {
            return Err(self.gap(
                at,
                "This append needs a proof for the destination, source and result.",
            ));
        }
        let Some((outer, slot)) = self.index(idx, frame, depth + 1)? else {
            return Err(self.gap(idx, "The append destination is not a row header."));
        };
        if self.allocations[outer].elements != values::Elements::DynamicRows
            || !matches!(
                self.expr(*val, frame, depth + 1)?,
                Value::Int(_) | Value::UnknownInt
            )
        {
            return Err(self.gap(
                at,
                "This append needs a verified scalar source and dynamic row header.",
            ));
        }
        let region = self
            .allocation_region(at, self.arenas.ambient)?
            .ok_or_else(|| self.gap(at, "The row's selected arena allocator is unproved."))?;
        let old = self.allocations[outer].entries.get(&slot).copied();
        let maximum = match old {
            None | Some(Value::EmptyRow) => 1,
            Some(Value::GrowingRow(id)) => {
                self.row_live(at, id)?;
                if self.growing_rows[id].region != region {
                    return Err(self.gap(at,"This append may select a different allocator following an earlier allocation failure."));
                }
                self.growing_rows[id].superseded = true;
                self.growing_rows[id].maximum + 1
            }
            _ => {
                return Err(self.gap(
                    idx,
                    "The existing row header has unknown capacity or allocator provenance.",
                ))
            }
        };
        self.observe_allocation(at, Some(region));
        let id = self.growing_rows.len();
        self.growing_rows.push(Row {
            region,
            maximum,
            superseded: false,
        });
        self.allocations[outer]
            .entries
            .insert(slot, Value::GrowingRow(id));
        Ok(Value::Unit)
    }
}
impl Execution<'_, '_> {
    // The local header is copied by value. Backing storage, including the
    // initialized prefix visible through older slices, is shared by identity.
    pub(super) fn make_buffer(
        &mut self,
        at: Ref,
        args: &[Ref],
        frame: &Frame,
        depth: usize,
    ) -> Result<Value> {
        let ty = args[0];
        let s = &self.r.sources[at.file];
        if self.read_only
            || self.arenas.ambient.is_some()
            || s.node(at.node).spans.contains_key("ellipsis")
            || !s.node(ty.node).op.is_empty()
            || self.role(ty, "capacity").is_some()
            || !self.r.native_builtin(self.field(ty, "elem")?, "int")
            || !args[1..]
                .iter()
                .all(|&v| self.stable_integer(v, frame).is_some())
        {
            return Err(self.gap(
                at,
                "This dynamic buffer needs a known element type, capacity and allocator.",
            ));
        }
        let n = self.integer(args[1], frame, depth + 1)?;
        let capacity = if args.len() == 3 {
            self.integer(args[2], frame, depth + 1)?
        } else {
            n
        };
        if !(0..=capacity).contains(&n) || !(1..=1_000_000).contains(&capacity) {
            return Err(self.gap(at, "Cannot establish a bounded buffer allocation."));
        }
        self.uses_runtime = true;
        let success = self.buffer_success(at)?;
        let (len, cap) = if success {
            (n as usize, capacity as usize)
        } else {
            (0, 0)
        };
        let id = self.allocations.len();
        self.allocations.push(Allocation {
            site: at,
            local: false,
            region: None,
            len: cap,
            freed: false,
            elements: values::Elements::Integers,
            entries: BTreeMap::new(),
        });
        self.buffers.insert(id);
        if success && self.coverage.reclaimed.contains_key(&at) {
            self.heap_cleanup.push((at, HeapOwner::Slice(id)));
        }
        self.record(
            at,
            format!(
                "Create dynamic buffer {} with length {len} and capacity {cap}.",
                id + 1
            ),
        );
        Ok(Value::Buffer { id, len, cap })
    }

    fn buffer_success(&mut self, at: Ref) -> Result<bool> {
        let success = self.decisions.next().ok_or(Stop::Branch(at))?;
        if !success {
            self.feasibility_gap.get_or_insert_with(|| {
                Event::at(
                    self.r,
                    at,
                    "This path requires an allocator failure that returns normally.",
                )
                .with_context(
                    self.r,
                    self.r.sources[at.file].text(at.node),
                    &self.calls,
                    self.detailed,
                )
            });
        }
        Ok(success)
    }

    pub(super) fn buffer_statement(
        &mut self,
        at: Ref,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<bool> {
        if self.kind(at) != "Call"
            || self.read_only
            || self.s(at).node(at.node).spans.contains_key("ellipsis")
        {
            return Ok(false);
        }
        let [address, arg] = self.list(at, "args")[..] else {
            return Ok(false);
        };
        if self.kind(address) != "Unary" || self.s(at).node(address.node).op != "&" {
            return Ok(false);
        }
        let target = self.field(address, "expr")?;
        if self.kind(target) != "Ident" {
            return Ok(false);
        }
        let name = self.text(target).to_owned();
        let Some(&Value::Buffer { mut id, len, cap }) = frame.get(&name) else {
            return Ok(false);
        };
        let c = self.field(at, "callee")?;
        let append = self.r.native_builtin(c, "append");
        let resize = self.r.native_builtin(c, "resize");
        if !append && !resize && !self.r.native_builtin(c, "reserve") {
            return Ok(false);
        }
        self.step(at, depth)?;
        if self.arenas.ambient.is_some()
            || self.released(id)
            || self.allocations[id].len != cap
            || cap == 0
            || self.stable_integer(arg, frame).is_none()
        {
            return Err(self.gap(
                at,
                "Buffer growth needs the current live header and an independent integer operand.",
            ));
        }
        let n = self.integer(arg, frame, depth + 1)?;
        let need = if append { len + 1 } else { n.max(0) as usize };
        if need > 1_000_000 {
            return Err(self.gap(at, "The requested capacity exceeds the checked size."));
        }
        if resize && need > len {
            // Odin zeros reused slots before attempting any allocation.
            self.allocations[id]
                .entries
                .retain(|&index, _| index < len || index >= need);
        }
        let new_len = if append || resize { need } else { len };
        let mut new_cap = cap;
        if need > cap {
            if !self.buffer_success(at)? {
                self.coverage.checked(at);
                return Ok(true);
            }
            // core_builtin.odin grows a single append to max(2*cap,8).
            new_cap = if append { (2 * cap).max(8) } else { need };
            if self.decisions.next().ok_or(Stop::Branch(at))? {
                let old = id;
                let site = self.allocations[old].site;
                let entries = std::mem::take(&mut self.allocations[old].entries);
                self.allocations[old].freed = true;
                self.relocated.insert(old);
                id = self.allocations.len();
                self.allocations.push(Allocation {
                    site,
                    local: false,
                    region: None,
                    len: new_cap,
                    freed: false,
                    elements: values::Elements::Integers,
                    entries,
                });
                self.buffers.insert(id);
                if self.coverage.reclaimed.contains_key(&site) {
                    self.heap_cleanup.push((site, HeapOwner::Slice(id)));
                }
                self.record(at,format!("Growth can relocate buffer {} to {}. Previous views still name the old storage.",old+1,id+1));
            } else {
                self.allocations[id].len = new_cap;
                self.record(at, format!("Buffer {} grows in place.", id + 1));
            }
        }
        if append {
            self.allocations[id].entries.insert(len, Value::Int(n));
        }
        frame.insert(
            name,
            Value::Buffer {
                id,
                len: new_len,
                cap: new_cap,
            },
        );
        self.coverage.checked(at);
        Ok(true)
    }
}
