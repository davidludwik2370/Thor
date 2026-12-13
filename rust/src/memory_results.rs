//! Check each result slot before introducing any destination. A skipped
//! assignment preserves the old bindings. A terminating arm has no result.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Slot {
    Plain,
    Text,
    OwnedText,
    DiscardedSet,
}

impl Check<'_, '_> {
    pub(super) fn result_slots(
        &mut self,
        at: Ref,
        count: usize,
        skip: bool,
        depth: usize,
    ) -> Option<Vec<Slot>> {
        if !(1..=64).contains(&count) || !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let n = s.node(at.node);
        if n.kind == "Call" {
            let (arity, text) = self.tuple_call(at, false, depth + 1)?;
            return (arity == count).then(|| {
                (0..count)
                    .map(|i| {
                        if text & (1 << i) != 0 {
                            Slot::Text
                        } else {
                            Slot::Plain
                        }
                    })
                    .collect()
            });
        }
        if n.kind != "SwitchExpr" {
            return None;
        }
        let reference = |v: &Json| {
            Span::from_wire(v)
                .and_then(|span| s.at(span, at.node))
                .map(r)
        };
        if let Some(node) = s.role(at.node, "selector") {
            if !self.expr(r(node), depth + 1) {
                return None;
            }
        }
        let mut joined = None;
        for case in n.data["cases"].as_array()? {
            if !case["statements"].as_array()?.is_empty() {
                return None;
            }
            for op in case["matches"].as_array()? {
                let v = reference(op)?;
                if !self.isolate_flags(|c| c.expr(v, depth + 1)) {
                    return None;
                }
            }
            let result = reference(&case["result"])?;
            if !self.step(result, depth + 1) {
                return None;
            }
            if skip && s.node(result.node).kind == "SwitchBreak" {
                continue;
            }
            if s.node(result.node).kind == "Call"
                && s.group(result.node, "args").is_empty()
                && self
                    .r
                    .native_builtin(r(s.role(result.node, "callee")?), "unreachable")
            {
                continue;
            }
            // A panic with a literal message cannot yield a borrowed slot.
            // Do not skip arbitrary no-return calls or computed messages.
            if s.node(result.node).kind == "Call"
                && self.r.native_builtin(r(s.role(result.node, "callee")?), "panic")
                && matches!(s.group(result.node,"args"), [v] if s.node(*v).kind=="Literal" && s.node(*v).op=="string")
            {
                self.uses_runtime = true;
                continue;
            }
            let mut slots = None;
            let phase = self.window;
            if !self.isolate_flags(|c| {
                slots = if s.node(result.node).kind == "SwitchResults" {
                    let args = s.group(result.node, "args");
                    if args.len() != count {
                        return false;
                    }
                    args.iter().map(|&v| c.slot(r(v), depth + 2)).collect()
                } else if count == 1 {
                    c.shapes
                        .constant_text(result, depth + 1)
                        .then(|| vec![Slot::Text])
                } else {
                    c.result_slots(result, count, false, depth + 1)
                };
                slots.is_some() && phase == c.window
            }) {
                return None;
            }
            if joined.is_some() && slots != joined {
                return None;
            }
            self.coverage.checked(result);
            joined = slots;
        }
        if joined.is_some() {
            self.coverage.checked(at);
        }
        joined
    }

    fn slot(&mut self, v: Ref, depth: usize) -> Option<Slot> {
        let s = &self.r.sources[v.file];
        if self.interpolation_fields(v, depth) {
            self.uses_runtime = true;
            self.coverage.checked(v);
            return Some(Slot::OwnedText);
        }
        if s.node(v.node).kind == "Compound"
            && s.role(v.node, "type").is_some_and(|ty| {
                s.node(ty).kind == "SetType"
                    && matches!(s.group(ty,"args"),[t] if values::number(self.r,Ref{node:*t,..v}))
            })
            && s.group(v.node, "elems")
                .iter()
                .all(|&node| self.assertion_operand(Ref { node, ..v }, depth + 1))
        {
            self.uses_runtime = true;
            self.coverage.checked(v);
            return Some(Slot::DiscardedSet);
        }
        if self.shapes.constant_text(v, depth + 1) {
            return Some(Slot::Text);
        }
        self.expr(v, depth + 1).then_some(Slot::Plain)
    }

    // Credit only direct per-slot allocations. The compiler frees anonymous
    // set temporaries discarded into _. A named string must reach its own
    // unconditional defer, with no intervening exit or owner replacement.
    fn switch_cleanup(&mut self, at: Ref, names: &[NodeId], slots: &[Slot], depth: usize) {
        let s = &self.r.sources[at.file];
        let Some(decl) = s.node(at.node).parent else {
            return;
        };
        let Some(block) = s.node(decl).parent else {
            return;
        };
        if s.node(block).kind != "Block" || s.group(decl, "values") != [at.node] {
            return;
        }
        let body = &s.node(block).children;
        let next = body.partition_point(|&n| s.node(n).span.start <= s.node(decl).span.start);
        let mut released = None;
        for &n in &body[next..] {
            if !self.step(Ref { node: n, ..at }, depth) {
                return;
            }
            if comment_group(s, n) {
                continue;
            }
            if s.node(n).kind == "Defer" {
                released = s
                    .role(n, "stmt")
                    .and_then(|node| self.deleted_local(Ref { node, ..at }))
                    .and_then(|v| self.r.symbol(v));
            }
            break;
        }
        let Some(cases) = s.node(at.node).data["cases"].as_array() else {
            return;
        };
        for case in cases {
            let Some(result) =
                Span::from_wire(&case["result"]).and_then(|span| s.at(span, at.node))
            else {
                continue;
            };
            if s.node(result).kind != "SwitchResults" {
                continue;
            }
            for ((&name, &slot), &node) in names.iter().zip(slots).zip(s.group(result, "args")) {
                let v = Ref { node, ..at };
                if let Some(credit @ None) = self.coverage.reclaimed.get_mut(&v) {
                    let discarded = slot == Slot::DiscardedSet
                        && s.text(name) == "_"
                        && s.node(node).kind == "Compound";
                    let kept = slot == Slot::OwnedText
                        && s.node(node).kind == "Interpolation"
                        && released.is_some()
                        && self.r.symbol(Ref { node: name, ..at }) == released;
                    if discarded || kept {
                        *credit = Some(true);
                    }
                }
            }
        }
    }

    pub(super) fn result_bindings(
        &mut self,
        at: Ref,
        names: &[NodeId],
        declare: bool,
        depth: usize,
    ) -> bool {
        let Some(slots) = self.result_slots(at, names.len(), !declare, depth + 1) else {
            return false;
        };
        let s = &self.r.sources[at.file];
        if declare && !self.coverage.reclaimed.is_empty() && s.node(at.node).kind == "SwitchExpr" {
            self.switch_cleanup(at, names, &slots, depth + 1);
        }
        names.iter().zip(slots).all(|(&node, slot)| {
            if s.node(node).kind != "Ident" {
                return false;
            }
            let name = s.text(node);
            if name == "_" {
                return true;
            }
            let v = Ref { node, ..at };
            match slot {
                Slot::Plain if !declare => self.local(v, Local::Scalar) || self.promoted_field(v),
                Slot::Text if !declare => self.local(v, Local::Text),
                Slot::Plain => self.bind(name, Local::Scalar),
                Slot::Text => self.bind(name, Local::Text),
                Slot::OwnedText if declare => self.bind(name, Local::OwnedText),
                _ => false,
            }
        })
    }
}
