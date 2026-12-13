//! Reuse the proof for a read-only expression. The syntax and literal
//! operations are fixed. Check the required live local bindings on every hit.
use super::*;

impl Check<'_, '_> {
    pub(super) fn read_argument(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if !matches!(
            s.node(at.node).kind.as_str(),
            "Compound" | "Binary" | "Unary" | "Paren"
        ) {
            return self.expr(at, depth);
        }
        if let Some(plan) = self.read_plans.get(&at) {
            if let Some(names) = plan {
                if names.iter().all(|name| self.local(*name, Local::Scalar)) {
                    return true;
                }
            }
            return self.expr(at, depth);
        }
        let mut names = Vec::new();
        let verified = self.read_tree(at, depth, &mut names);
        self.read_plans.insert(at, verified.then_some(names));
        verified || self.expr(at, depth)
    }

    fn read_tree(&mut self, at: Ref, depth: usize, names: &mut Vec<Ref>) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |node| Ref { node, ..at };
        match n.kind.as_str() {
            "Ident" if self.local(at, Local::Scalar) => {
                names.push(at);
                true
            }
            "Literal" => matches!(n.op.as_str(), "integer" | "float" | "rune"),
            "Ident" | "ImplicitSelector" => self.shapes.literal(at, depth + 1),
            "Compound" => {
                s.role(at.node, "type")
                    .is_none_or(|t| self.shapes.plain(child(t), depth + 1))
                    && s.group(at.node, "elems")
                        .iter()
                        .all(|v| self.read_tree(child(*v), depth + 1, names))
            }
            "Binary"
                if matches!(
                    n.op.as_str(),
                    "+" | "-" | "*" | "/" | "%" | "==" | "!=" | "<" | "<=" | ">" | ">="
                ) =>
            {
                ["left", "right"].iter().all(|role| {
                    s.role(at.node, role)
                        .is_some_and(|v| self.read_tree(child(v), depth + 1, names))
                })
            }
            "Paren" | "Unary"
                if n.kind == "Paren" || matches!(n.op.as_str(), "+" | "-" | "!" | "~") =>
            {
                s.role(at.node, "expr")
                    .is_some_and(|v| self.read_tree(child(v), depth + 1, names))
            }
            _ => false,
        }
    }
}
