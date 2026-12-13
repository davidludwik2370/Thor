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
