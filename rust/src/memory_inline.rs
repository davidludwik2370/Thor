//! A fixed-capacity dynamic array has inline backing. Synchronous operations
//! on reference-free elements cannot relocate it or retain a slice of it.
use super::*;

impl Check<'_, '_> {
    pub(super) fn fixed_storage(&mut self, at: Ref, mut depth: usize) -> Option<()> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Ident" {
            return None;
        }
        let sym = &self.r.symbols[self.r.symbol(at)?];
        if sym.reference.file != at.file {
            return None;
        }
        let mut ty = Ref {
            node: sym.annotation?,
            ..at
        };
        if self.local(at, Local::Borrow) {
            if s.node(ty.node).kind != "PointerType" {
                return None;
            }
            ty.node = s.role(ty.node, "elem")?;
        } else if !self.local(at, Local::Scalar) && !self.local(at, Local::Array) {
            return None;
        }
        loop {
            if !self.step(ty, depth) {
                return None;
            }
            let t = &self.r.sources[ty.file];
            if t.node(ty.node).kind != "Ident" {
                break;
            }
            ty = values::constant(self.r, ty)?;
            depth += 1;
        }
        let t = &self.r.sources[ty.file];
        (t.node(ty.node).kind == "DynamicArrayType"
            && t.role(ty.node, "capacity").is_some()
            && self.shapes.plain(ty, depth + 1))
        .then_some(())
    }
    pub(super) fn inline_operation(
        &mut self,
        at: Ref,
        callee: Ref,
        args: &[NodeId],
        depth: usize,
    ) -> bool {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let name = s.text(callee.node).rsplit('.').next().unwrap_or("");
        if !matches!(name, "clear" | "pop" | "append" | "shuffle")
            || s.node(at.node).spans.contains_key("ellipsis")
        {
            return false;
        }
        let [base, others @ ..] = args else {
            return false;
        };
        if name == "shuffle" {
            return others.is_empty()
                && s.node(*base).kind == "Slice"
                && ["low", "high"].iter().all(|k| s.role(*base, k).is_none())
                && self.r.library_member(callee, "core:math/rand").as_deref() == Some(name)
                && s.role(*base, "expr")
                    .is_some_and(|id| self.fixed_storage(r(id), depth + 1).is_some());
        }
        if !self.r.native_builtin(callee, name) {
            return false;
        }
        let local = if s.node(*base).kind == "Unary" && s.node(*base).op == "&" {
            let Some(id) = s.role(*base, "expr") else {
                return false;
            };
            r(id)
        } else if self.local(r(*base), Local::Borrow) {
            r(*base)
        } else {
            return false;
        };
        if self.fixed_storage(local, depth + 1).is_none() {
            return false;
        }
        // pop relies on the pinned runtime's checked non-empty assertion.
        // Unchecked configurations cannot acquire this contract.
        self.uses_runtime = true;
        if name == "append" {
            !others.is_empty() && others.iter().all(|&id| self.expr(r(id), depth + 1))
        } else {
            others.is_empty()
        }
    }
}
