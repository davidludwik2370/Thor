use super::*;

#[path = "index_plan.rs"]
mod index_plan;

pub(super) fn slice_read(
    this: &mut Lower<'_, '_>,
    id: NodeId,
    base: NodeId,
    bound: NodeId,
    stem: &str,
    sequence: &str,
    len: &str,
) -> Result<Code> {
    let header = this.render(base, None, false)?;
    let subscript = this.render(bound, None, false)?;
    let location = this.source_location(bound);
    let checked = this.checking_state(id, "bounds_check") != -1;
    Ok(index_plan::body(this, index_plan::Read {
        id, base, bound, stem, sequence, len, header, subscript, location, checked,
    }))
}
