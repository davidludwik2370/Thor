//! Region-local self references. The invariant starts at zero initialization.
//! A link may only be installed from the very same binding. No general
//! dereference, return, header copy, resize, direct delete or call is implied.
use super::*;

impl Check<'_, '_> {
    pub(super) fn closed_layout(&mut self, decl: Ref, ty: Ref, depth: usize) -> bool {
        let s = &self.r.sources[ty.file];
        let at = |node| Ref { node, ..ty };
        let Some(fields) = s.role(ty.node, "fields") else {
            return false;
        };
        if s.node(ty.node).kind != "StructType"
            || has_directive(s.text(ty.node), &[])
            || s.role(ty.node, "params").is_some()
        {
            return false;
        }
        let mut linked = false;
        let ok = s.node(fields).children.iter().all(|&field| {
            if !self.step(at(field), depth)
                || s.node(field).kind != "Field"
                || s.role(field, "default").is_some()
                || s.node(field).data["using_field"] == true
                || !s.group(field, "attributes").is_empty()
            {
                return false;
            }
            let Some(t) = s.role(field, "type") else {
                return false;
            };
            if (s.node(t).kind == "PointerType"
                || s.node(t).kind == "ArrayType"
                    && s.node(t).op.is_empty()
                    && s.role(t, "len").is_none())
                && s.role(t, "elem").is_some_and(|v| {
                    s.node(v).kind == "Ident"
                        && self
                            .r
                            .symbol(at(v))
                            .is_some_and(|id| self.r.symbols[id].reference == decl)
                })
            {
                linked = true;
                return true;
            }
            self.shapes.plain(at(t), depth + 1)
        });
        ok && linked
    }

    pub(super) fn closed_slice(&mut self, call: Ref, depth: usize) -> bool {
        let s = &self.r.sources[call.file];
        let at = |node| Ref { node, ..call };
        let [ty, len] = s.group(call.node, "args") else {
            return false;
        };
        s.node(call.node).kind == "Call"
            && !s.node(call.node).spans.contains_key("ellipsis")
            && s.role(call.node, "callee")
                .is_some_and(|c| self.r.native_builtin(at(c), "make"))
            && s.node(*ty).kind == "ArrayType"
            && s.node(*ty).op.is_empty()
            && s.role(*ty, "len").is_none()
            && s.role(*ty, "elem")
                .is_some_and(|id| self.local(at(id), Local::ClosedType))
            && self.assertion_operand(at(*len), depth + 1)
    }

    fn closed_base(&mut self, value: Ref, depth: usize) -> Option<Ref> {
        let s = &self.r.sources[value.file];
        let at = |node| Ref { node, ..value };
        if self.local(value, Local::ClosedRecord) {
            return Some(value);
        }
        if s.node(value.node).kind != "Index" {
            return None;
        }
        let table = at(s.role(value.node, "expr")?);
        (self.local(table, Local::ClosedSlice)
            && self.assertion_operand(at(s.role(value.node, "index")?), depth + 1))
        .then_some(table)
    }

    pub(super) fn closed_read(&mut self, value: Ref, depth: usize) -> bool {
        self.local(value, Local::ClosedSlice) || self.closed_base(value, depth).is_some()
    }

    pub(super) fn closed_link(&mut self, dst: Ref, src: Ref, depth: usize) -> bool {
        let s = &self.r.sources[dst.file];
        let at = |node| Ref { node, ..dst };
        if s.node(dst.node).kind != "Selector" || s.node(dst.node).op != "." {
            return false;
        }
        let Some(base) = s
            .role(dst.node, "expr")
            .and_then(|v| self.closed_base(at(v), depth + 1))
        else {
            return false;
        };
        let address = if s.node(src.node).kind == "Unary" && s.node(src.node).op == "&" {
            s.role(src.node, "expr")
                .and_then(|v| self.closed_base(at(v), depth + 1))
        } else if self.local(src, Local::ClosedSlice) {
            Some(src)
        } else {
            None
        };
        // Matching the type is insufficient. A different owner could be
        // destroyed while this record still contains a reference to it.
        address.is_some_and(|v| {
            self.r
                .symbol(base)
                .is_some_and(|id| self.r.symbol(v) == Some(id))
        })
    }
}
