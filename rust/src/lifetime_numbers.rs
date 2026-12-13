//! Cleanup of anonymous logical operands does not depend on proving main.
//! A comparison consumes its inputs. An arithmetic result can itself be a
//! new owner, so follow the chain all the way to its consuming context.
use super::*;

impl Analysis<'_, '_> {
    pub(super) fn consumed_number(&mut self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        if !s.thor || self.r.logical_constructor(at).is_none() {
            return false;
        }
        let mut current = at.node;
        for parent in s.ancestors(at.node).take(MAX_VALUE_DEPTH) {
            let site = Ref { node: parent, ..at };
            let n = s.node(parent);
            match n.kind.as_str() {
                "Paren" => {}
                "Binary" | "Unary" if self.r.logical_operator(site, None) => {
                    if matches!(n.op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") {
                        return true;
                    }
                }
                "OrElse"
                    if ["x", "y"]
                        .iter()
                        .any(|k| s.role(parent, k) == Some(current)) => {}
                "Assignment" if s.group(parent, "rhs") == [current] => {
                    let [dst] = s.group(parent, "lhs") else {
                        return false;
                    };
                    if s.node(*dst).kind != "Ident" {
                        return false;
                    }
                    let Some(id) = self.r.symbol(Ref { node: *dst, ..at }) else {
                        return false;
                    };
                    let decl = self.r.symbols[id].reference;
                    return decl.file == at.file
                        && s.group(decl.node, "names").len() == 1
                        && self.deferred_number(decl);
                }
                "Interpolation" => return s.group(parent, "args").contains(&current),
                "Declaration" if s.group(parent, "values") == [current] => {
                    // Constant digit packets have no runtime allocation here.
                    // A materialized copy is checked at its own declaration.
                    if !n.mutable && !n.immutable {
                        return s.group(parent, "names").len() == 1
                            && self
                                .r
                                .logical_constant_type(Ref {
                                    node: current,
                                    ..at
                                })
                                .is_some();
                    }
                    return self.deferred_number(site);
                }
                _ => return false,
            }
            current = parent;
        }
        false
    }
}
