//! Exclusive, flat storage. No reference may be carried by an element.
//! A comprehension is checked once for an arbitrary induction variable.
use super::*;

impl Check<'_, '_> {
    pub(super) fn fresh_slice_result(&mut self, p: Ref, depth: usize) -> bool {
        let s = &self.r.sources[p.file];
        s.role(p.node,"type").and_then(|sig|s.role(sig,"results")).is_some_and(|list|
            matches!(s.node(list).children.as_ref(),[f] if s.role(*f,"default").is_none() && s.group(*f,"attributes").is_empty()
                && s.group(*f,"names").iter().all(|n|s.names.get(s.node(*n).name)=="_")
                && s.role(*f,"type").is_some_and(|node|self.flat_slice_type(Ref{node,..p},depth+1))))
    }

    pub(super) fn flat_storage(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        if s.node(at.node).kind == "Comprehension" {
            return self.project_collection(at, depth + 1);
        }
        if s.node(at.node).kind == "OrPanic" && self.step(at, depth) {
            let call = child(s.role(at.node,"expr")?);
            // On failure this path terminates. Do not discard arbitrary
            // optional statuses or assume a user procedure is an allocator.
            if s.node(call.node).kind == "Call" && s.role(call.node,"callee")
                .is_some_and(|c| self.r.native_builtin(child(c),"make")) {
                return self.flat_storage(call, depth + 1);
            }
            return None;
        }
        if s.node(at.node).kind != "Call" {
            return None;
        }
        let callee = child(s.role(at.node, "callee")?);
        let args = s.group(at.node, "args");
        if self.r.native_builtin(callee, "make") {
            let (&ty, sizes) = args.split_first()?;
            // Success and failure both leave a private table of inline data.
            // Do not import a slot address, reference key or owning payload.
            if sizes.is_empty() && self.map_shape(child(ty)) == Some(Local::PlainMap) {
                self.coverage.checked(at);
                return Some(Local::PlainMap);
            }
            let kind = if sizes.len() == 1 && self.flat_slice_type(child(ty), depth + 1) {
                Local::SliceOwner
            } else if sizes.len() <= 2 && self.owned_array_type(child(ty), depth + 1) {
                Local::ArrayOwner
            } else {
                return None;
            };
            // Exclude explicit allocators, including unnamed arguments.
            if sizes
                .iter()
                .all(|n| s.node(*n).kind == "Literal" && s.node(*n).op == "integer"
                    || s.node(*n).kind=="Call" && s.role(*n,"callee").is_some_and(|c|self.r.native_builtin(child(c),"len"))
                        && matches!(s.group(*n,"args"),[v] if self.live_flat_slice(child(*v),depth+1)))
            {
                return Some(kind);
            }
        } else if matches!(args,[v] if s.text(callee.node).rsplit('.').next()==Some("clone")
            && self.r.library_member(callee,"core:slice").as_deref()==Some("clone")
            && self.live_flat_slice(child(*v),depth+1))
        {
            self.coverage.checked(at);
            return Some(Local::SliceOwner);
        }
        None
    }
    // Each address is stable until the stores. The RHS is evaluated as a
    // snapshot, including overlapping reads and writes to a repeated index.
    pub(super) fn slice_stores(
        &mut self,
        at: Ref,
        lhs: &[NodeId],
        rhs: &[NodeId],
        depth: usize,
    ) -> bool {
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        lhs.len() == rhs.len()
            && lhs.iter().all(|&n| {
                s.node(n).kind == "Index"
                    && s.role(n, "expr")
                        .is_some_and(|b| self.local(child(b), Local::SliceOwner)
                            || self.local(child(b), Local::Table) && self.r.symbol(child(b)).is_some_and(|id| {
                                let sym=&self.r.symbols[id];
                                !sym.parameter && !sym.constant && !sym.immutable
                                    && sym.value.is_some_and(|v|self.r.sources[sym.reference.file].node(v).kind=="Compound")
                            })
                            || self.materialized_field(child(b), true, depth + 1))
                    && s.role(n, "index")
                        .is_some_and(|i| self.assertion_operand(child(i), depth + 1))
            })
            && rhs
                .iter()
                .all(|&v| self.assertion_operand(child(v), depth + 1))
    }
}
