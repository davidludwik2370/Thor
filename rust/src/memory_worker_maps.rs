//! Rows of independent map headers. Each disjoint worker may grow its own
//! header. After join, range copies are read-only and the outer allocation
//! must outlive any deferred traversal of its rows.
use super::*;

impl Check<'_, '_> {
    pub(super) fn inline_map(&mut self, ty: Ref, depth: usize) -> Option<Ref> {
        let map = self.record_definition(ty, depth + 1)?;
        let s = &self.r.sources[map.file];
        if s.node(map.node).kind != "MapType" || has_directive(s.text(map.node), &[]) {
            return None;
        }
        for key in ["key", "value"] {
            let t = Ref {
                node: s.role(map.node, key)?,
                ..map
            };
            if !self.shapes.plain(t, depth + 1) {
                return None;
            }
        }
        Some(map)
    }
    pub(super) fn map_rows(&self, at: Ref) -> Option<(Ref, bool)> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Ident" {
            return None;
        }
        let Local::MapRows(ty, cleanup) = *self.locals.get(s.text(at.node))? else {
            return None;
        };
        Some((ty, cleanup))
    }
    pub(super) fn defer_map_rows(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let Some(range) = s.role(at.node, "stmt") else {
            return false;
        };
        if s.node(range).kind != "Range"
            || !s.node(range).op.is_empty()
            || ["init", "value_type", "index_type"]
                .iter()
                .any(|k| s.role(range, k).is_some())
        {
            return false;
        }
        let Some(base) = s.role(range, "expr") else {
            return false;
        };
        let Some((ty, false)) = self.map_rows(r(base)) else {
            return false;
        };
        if !self.deferred.contains(s.text(base))
            || !self.r.symbol(r(base)).is_some_and(|i| {
                let decl = self.r.symbols[i].reference;
                decl.file == at.file && s.node(decl.node).parent == s.node(at.node).parent
            })
        {
            return false;
        }
        let [name] = s.group(range, "names") else {
            return false;
        };
        let Some(body) = s.role(range, "body") else {
            return false;
        };
        let [stmt] = s.node(body).children.as_ref() else {
            return false;
        };
        if s.node(*name).kind != "Ident"
            || s.node(body).kind != "Block"
            || s.node(*stmt).kind != "ExpressionStatement"
            || !self.step(r(range), depth)
        {
            return false;
        }
        let Some(call) = s.role(*stmt, "expr") else {
            return false;
        };
        let [arg] = s.group(call, "args") else {
            return false;
        };
        if s.node(call).kind != "Call"
            || !s
                .role(call, "callee")
                .is_some_and(|n| self.r.native_builtin(r(n), "delete"))
            || s.node(*arg).kind != "Ident"
            || !self
                .r
                .symbol(r(*arg))
                .is_some_and(|i| Some(i) == self.r.symbol(r(*name)))
        {
            return false;
        }
        self.locals
            .insert(s.text(base).to_owned(), Local::MapRows(ty, true));
        self.coverage.checked(r(call));
        true
    }
}
