//! Optional companion to the structural proof. Track cleanup independently
//! of access safety. A completed scope must cover every owned declaration.
//! Unknown kinds or paths with an exit before registration fail closed.
use super::*;

#[derive(Default)]
pub(super) struct Audit {
    pub(super) blocked: bool,
    owners: HashMap<Ref, Local>,
    transfers: HashMap<Ref, Ref>,
    drained: HashSet<(Ref, Ref)>,
    resources: HashSet<Ref>,
    statements: HashSet<Ref>,
}

impl Audit {
    fn complete_owner(
        &self,
        c: &Check<'_, '_>,
        name: Ref,
        kind: Local,
        remaining: &mut usize,
    ) -> bool {
        let s = &c.r.sources[name.file];
        let Some(decl) = s.node(name.node).parent else {
            return false;
        };
        let Some(block) = s.node(decl).parent else {
            return false;
        };
        if s.node(block).kind != "Block" || s.group(decl, "names") != [name.node] {
            return false;
        }
        // Charge even the prefix used to locate this declaration. A large
        // block of owners cannot turn the final scope walk into quadratic work.
        let Some(next) = remaining.checked_sub(s.node(block).children.len()) else {
            return false;
        };
        *remaining = next;
        let r = |node| Ref { node, ..name };
        let Some(id) = c.r.symbol(name) else {
            return false;
        };
        let refers = |n| s.node(n).kind == "Ident" && c.r.symbol(r(n)) == Some(id);
        let Some(start) = s.node(block).children.iter().position(|&n| n == decl) else {
            return false;
        };
        let mut following = s.node(block).children[start + 1..]
            .iter()
            .copied()
            .filter(|n| !comment_group(s, *n));
        if matches!(kind, Local::PendingImage | Local::PendingTarget) {
            return self.resources.contains(&name)
                && following.next().is_some_and(|n| {
                    s.node(n).kind == "If"
                        && self.statements.contains(&r(n))
                        && s.role(n, "cond")
                            .is_some_and(|cond| s.descendants(cond).any(refers))
                });
        }
        if kind == Local::Builder {
            // A builder's storage belongs to the returned string. Only a
            // single, unconditional builder return can discharge the debt.
            let Some(last) = following.next_back() else {
                return false;
            };
            if s.node(last).kind != "Return" || !self.statements.contains(&r(last)) {
                return false;
            }
            let [v] = s.group(last, "values") else {
                return false;
            };
            if !matches!(s.group(*v,"args"),[arg] if refers(*arg))
                || !s.role(*v, "callee").is_some_and(|n| {
                    c.r.library_member(r(n), "core:strings").as_deref() == Some("to_string")
                })
            {
                return false;
            }
            return following.all(|n| {
                !s.descendants(n).chain([n]).any(|i| {
                    matches!(
                        s.node(i).kind.as_str(),
                        "Return" | "OrReturn" | "OrBreak" | "OrContinue"
                    )
                })
            });
        }
        if matches!(kind, Local::NestedOwner(_)) {
            let Some(site) = self.transfers.get(&name) else {
                return false;
            };
            // The separately checked transfer consumes this owner on both
            // outcomes. It must be unconditional in this very block.
            for n in following {
                if s.descendants(n).any(|i| s.node(i).kind.starts_with("Or")) {
                    return false;
                }
                if s.node(site.node).parent == Some(n)
                    && matches!(
                        s.node(n).kind.as_str(),
                        "Assignment" | "Declaration" | "ExpressionStatement"
                    )
                {
                    return true;
                }
                if !matches!(
                    s.node(n).kind.as_str(),
                    "ExpressionStatement" | "Assignment" | "Declaration"
                ) {
                    return false;
                }
            }
            return false;
        }

        for n in following {
            if !self.statements.contains(&r(n)) {
                return false;
            }
            match s.node(n).kind.as_str() {
                "Declaration" if !s.descendants(n).any(|i| s.node(i).kind.starts_with("Or")) => {
                    continue
                }
                "Defer" => {}
                _ => return false,
            }
            if matches!(kind, Local::NestedArray(_)) && !self.drained.contains(&(name, r(n))) {
                continue;
            }
            let Some(stmt) = s.role(n, "stmt") else {
                return false;
            };
            let stmts = if s.node(stmt).kind == "Block" {
                s.node(stmt).children.as_ref()
            } else {
                std::slice::from_ref(&stmt)
            };
            if stmts.iter().any(|&st| {
                s.node(st).kind == "ExpressionStatement"
                    && s.role(st, "expr").is_some_and(|expr| {
                        s.node(expr).kind == "Call"
                            && s.role(expr, "callee")
                                .is_some_and(|v| c.r.native_builtin(r(v), "delete"))
                            && matches!(s.group(expr,"args"),[arg] if refers(*arg))
                    })
            }) {
                return true;
            }
        }
        false
    }
    pub(super) fn complete(self, c: &Check<'_, '_>) -> bool {
        if self.blocked || self.owners.is_empty() {
            return false;
        }
        let mut remaining = values::WORK_LIMIT;
        self.owners
            .iter()
            .all(|(&name, &kind)| self.complete_owner(c, name, kind, &mut remaining))
    }
}

impl Check<'_, '_> {
    pub(super) fn cleanup_statement(&mut self, at: Ref) {
        let Some(audit) = &mut self.cleanup else {
            return;
        };
        if audit.blocked {
            return;
        }
        if audit.statements.len() >= values::WORK_LIMIT {
            audit.blocked = true;
            return;
        }
        audit.statements.insert(at);
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Declaration" {
            return;
        }
        for &n in s.group(at.node, "names") {
            let name = Ref { node: n, ..at };
            let Some(&kind) = self.locals.get(s.text(n)) else {
                audit.blocked = true;
                return;
            };
            match kind {
                Local::Scalar
                | Local::LiteralBool(..)
                | Local::Array
                | Local::Record(_)
                | Local::RecordRoot(_)
                | Local::RecordView(_)
                | Local::Procedure
                | Local::StaticValue
                | Local::Buffer
                | Local::Table
                | Local::BorrowedCstring
                | Local::Text
                | Local::LabelBuffer
                | Local::AsciiText
                | Local::FormatBuffer
                | Local::FormattedText
                | Local::PixelView => {}
                Local::SliceOwner
                | Local::Builder
                | Local::OwnedText
                | Local::TextParts
                | Local::ArrayOwner
                | Local::NestedArray(_)
                | Local::NestedOwner(_)
                | Local::RecordQueue(..)
                | Local::PendingImage
                | Local::PendingTarget => {
                    if audit
                        .owners
                        .insert(name, kind)
                        .is_some_and(|prev| prev != kind)
                    {
                        audit.blocked = true;
                    }
                }
                _ => {
                    audit.blocked = true;
                }
            }
        }
    }

    pub(super) fn cleanup_transfer(&mut self, owner: Ref, call: Ref) {
        if let Some(a) = &mut self.cleanup {
            let Some(id) = self.r.symbol(owner) else {
                a.blocked = true;
                return;
            };
            let name = Ref {
                node: self.r.symbols[id].name_node,
                ..owner
            };
            a.transfers.insert(name, call);
        }
    }
    pub(super) fn cleanup_drain(&mut self, owner: Ref, at: Ref) {
        if let Some(a) = &mut self.cleanup {
            let Some(id) = self.r.symbol(owner) else {
                a.blocked = true;
                return;
            };
            a.drained.insert((
                Ref {
                    node: self.r.symbols[id].name_node,
                    ..owner
                },
                at,
            ));
        }
    }
    pub(super) fn cleanup_resource(&mut self, owner: Ref, complete: bool) {
        if let Some(a) = &mut self.cleanup {
            let Some(id) = self.r.symbol(owner) else {
                a.blocked = true;
                return;
            };
            if !complete {
                a.blocked = true;
            }
            a.resources.insert(Ref {
                node: self.r.symbols[id].name_node,
                ..owner
            });
        }
    }
}
