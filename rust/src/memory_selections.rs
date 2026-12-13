//! Compile-time selection splices bindings into the enclosing scope. Only
//! join matching inert constants. A missing arm must not invent a binding.
use super::*;
impl Check<'_, '_> {
    fn constant_arm(&mut self, at: Ref, nodes: &[NodeId], depth: usize) -> Option<(String, Local)> {
        let s = &self.r.sources[at.file];
        let [id] = nodes else { return None };
        let n = s.node(*id);
        if !self.step(Ref { node: *id, ..at }, depth) {
            return None;
        }
        if n.kind == "When" {
            return self.join_constants(Ref { node: *id, ..at }, depth + 1);
        }
        let [name] = s.group(*id, "names") else {
            return None;
        };
        let [value] = s.group(*id, "values") else {
            return None;
        };
        if n.kind != "Declaration"
            || n.mutable
            || n.immutable
            || s.role(*id, "type").is_some()
            || s.node(*name).kind != "Ident"
            || !s.group(*id, "attributes").is_empty()
            || !crate::scoped::names(s, *id).is_empty()
        {
            return None;
        }
        let v = Ref { node: *value, ..at };
        let kind = if self.shapes.constant_text(v, depth + 1) {
            Local::Text
        } else if self.shapes.literal(v, depth + 1) {
            Local::Scalar
        } else {
            return None;
        };
        Some((s.text(*name).to_owned(), kind))
    }
    pub(super) fn join_constants(&mut self, at: Ref, depth: usize) -> Option<(String, Local)> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        let body = s.role(at.node, "body")?;
        if s.node(body).kind != "Block" {
            return None;
        }
        let list = &s.node(body).children;
        if s.node(at.node).kind == "When" {
            let alt = s.role(at.node, "else")?;
            let first = self.constant_arm(at, list, depth + 1)?;
            let other = if s.node(alt).kind == "Block" {
                self.constant_arm(at, &s.node(alt).children, depth + 1)?
            } else {
                self.constant_arm(at, &[alt], depth + 1)?
            };
            return (first == other).then_some(first);
        }
        let mut default = false;
        let mut merged = None;
        for &arm in list.iter() {
            if s.node(arm).kind != "Case" {
                return None;
            }
            default |= s.group(arm, "types").is_empty();
            let next = self.constant_arm(at, s.group(arm, "body"), depth + 1)?;
            if merged.as_ref().is_some_and(|prev| *prev != next) {
                return None;
            }
            merged = Some(next);
        }
        default.then_some(merged)?
    }
    // A compile-time block containing only checks cannot change the
    // enclosing lifetime state. For a literal guard the inactive side
    // need not even type-check. Otherwise require both sides to pass.
    pub(super) fn when_checks(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let Some(cond) = s.role(at.node, "cond").map(r) else {
            return false;
        };
        let selected = if self.numbers { super::number_condition(self.r, cond) } else { None };
        ["body", "else"].iter().all(|k| {
            if selected.is_some_and(|take|take != (*k=="body")){return true;}
            self.r
                .native_builtin(cond, if *k == "body" { "false" } else { "true" })
                || s.role(at.node, k).is_none_or(|arm| {
                    s.node(arm).kind == "Block"
                        && s.node(arm)
                            .children
                            .iter()
                            .all(|&id| match s.node(id).kind.as_str() {
                                "When" => self.when_checks(r(id), depth + 1),
                                "ExpressionStatement" => {
                                    s.role(id, "expr").is_some_and(|v| {
                                        s.node(v).kind == "Call"
                                            && s.role(v, "callee").is_some_and(|c| {
                                                self.r.native_builtin(r(c), "assert")
                                            })
                                    }) && self.stmt(r(id), depth + 1)
                                }
                                _ => comment_group(s, id),
                            })
                })
        })
    }
    pub(super) fn selected_constant(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        let node = match s.node(at.node).kind.as_str() {
            "WhenExpr" => s.role(
                at.node,
                if self.r.condition(Ref {
                    node: s.role(at.node, "cond")?,
                    ..at
                })? {
                    "x"
                } else {
                    "y"
                },
            )?,
            "CompileSwitchExpr" => {
                let span = self.r.compile_switch_selected(at, &Default::default())?;
                let cases = s.node(at.node).data["cases"].as_array()?;
                let arm = cases.iter().find(|v| {
                    v["start"].as_u64() == Some(span.start as u64)
                        && v["end"].as_u64() == Some(span.end as u64)
                })?;
                s.at(Span::from_wire(&arm["result"])?, at.node)?
            }
            _ => return None,
        };
        let v = Ref { node, ..at };
        if self.shapes.constant_text(v, depth + 1) {
            Some(Local::Text)
        } else {
            self.shapes.literal(v, depth + 1).then_some(Local::Scalar)
        }
    }
}
