//! Small source-bound library contracts. Only the default allocator and
//! comparator are covered. Check borrows at each use, including in assertions.
use super::*;

impl Check<'_, '_> {
    pub(super) fn library_buffer(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Call" {
            return None;
        }
        let callee = Ref {
            node: s.role(at.node, "callee")?,
            ..at
        };
        let [arg] = s.group(at.node, "args") else {
            return None;
        };
        if s.text(callee.node).rsplit('.').next() == Some("resource_path")
            && crate::evaluation::library_member(self.r, callee, "thor:app").as_deref()
                == Some("resource_path")
            && self.text_value(Ref { node: *arg, ..at }, depth + 1)
        {
            self.coverage.checked(at);
            return Some(Local::OwnedText);
        }
        if s.text(callee.node).rsplit('.').next() == Some("sorted")
            && crate::evaluation::library_member(self.r, callee, "thor:basic").as_deref()
                == Some("sorted")
            && self.live_flat_slice(Ref { node: *arg, ..at }, depth + 1)
        {
            self.uses_runtime = true;
            self.coverage.checked(at);
            return Some(Local::SliceOwner);
        }
        None
    }

    pub(super) fn library_read(&mut self, at: Ref, callee: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let arg = |node| Ref { node, ..at };
        let args = s.group(at.node, "args");
        let simple_text = |v| {
            self.local(arg(v), Local::Text)
                || self.local(arg(v), Local::OwnedText)
                || s.node(v).kind == "Literal" && s.node(v).op == "string"
        };
        let ok = match s.text(callee.node).rsplit('.').next() {
            Some("sum") => {
                matches!(args,[v] if s.node(*v).kind == "Ident"
                && self.readable_sequence(arg(*v)))
                    && crate::evaluation::library_member(self.r, callee, "thor:basic").as_deref()
                        == Some("sum")
            }
            Some("_int") => {
                matches!(args,[v] if simple_text(*v))
                    && crate::evaluation::library_member(self.r, callee, "thor:basic").as_deref()
                        == Some("_int")
            }
            Some(name @ ("has_prefix" | "has_suffix")) => {
                matches!(args,[a,b] if simple_text(*a) && simple_text(*b))
                    && self.r.library_member(callee, "core:strings").as_deref() == Some(name)
            }
            _ => false,
        };
        if ok && self.step(at, depth) {
            self.coverage.checked(at);
            return true;
        }
        false
    }
}
