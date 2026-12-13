//! Flow facts for directly accessed, literal-initialized package Booleans.
//! A missing bit means unknown. Tracking fewer flags only loses precision.
use super::*;

#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub(super) struct Facts {
    yes: u64,
    no: u64,
}

impl Facts {
    pub(super) fn known(self) -> u64 {
        self.yes | self.no
    }

    pub(super) fn masked(self, mask: u64) -> Self {
        Self {
            yes: self.yes & mask,
            no: self.no & mask,
        }
    }

    pub(super) fn forget(&mut self, mask: u64) {
        self.yes &= !mask;
        self.no &= !mask;
    }

    pub(super) fn assume(&mut self, bit: u64, value: bool) {
        if value {
            self.yes |= bit;
        } else {
            self.no |= bit;
        }
    }
}

#[derive(Default)]
pub(super) struct Flags {
    bits: HashMap<Ref, u64>,
    pub(super) facts: Facts,
    pub(super) writes: u64,
    // Guards pruned and callee preconditions used to prove this body.
    pub(super) required: u64,
}

impl Flags {
    fn bit(&mut self, flag: Ref) -> u64 {
        let next = self.bits.len();
        if next >= u64::BITS as usize {
            return self.bits.get(&flag).copied().unwrap_or(0);
        }
        *self.bits.entry(flag).or_insert_with(|| 1 << next)
    }

    pub(super) fn invalidate(&mut self, mask: u64) {
        self.writes |= mask;
        self.facts.forget(mask);
    }
}

impl Check<'_, '_> {
    fn flag_bit(&mut self, at: Ref) -> u64 {
        self.flag_decl(at).map_or(0, |decl| self.flags.bit(decl))
    }

    // A bare name, optionally negated, has no intervening evaluation effects.
    fn guard_name(&self, at: Ref) -> Option<(Ref, bool)> {
        let s = &self.r.sources[at.file];
        let negated = s.node(at.node).kind == "Unary" && s.node(at.node).op == "!";
        let name = if negated {
            Ref {
                node: s.role(at.node, "expr")?,
                ..at
            }
        } else {
            at
        };
        (s.node(name.node).kind == "Ident").then_some((name, !negated))
    }

    pub(super) fn record_flag_assignment(&mut self, at: Ref) {
        let s = &self.r.sources[at.file];
        let lhs = s.group(at.node, "lhs");
        let rhs = s.group(at.node, "rhs");
        let mut writes = 0;
        for &id in lhs {
            writes |= self.flag_bit(Ref { node: id, ..at });
        }
        if writes == 0 {
            return;
        }
        self.flags.invalidate(writes);
        if let ([_], [v]) = (lhs, rhs) {
            let v = Ref { node: *v, ..at };
            if self.r.native_builtin(v, "true") {
                self.flags.facts.assume(writes, true);
            } else if self.r.native_builtin(v, "false") {
                self.flags.facts.assume(writes, false);
            }
        }
    }

    pub(super) fn flag_if(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let child = |key| s.role(at.node, key).map(|node| Ref { node, ..at });
        let (Some(cond), Some(body)) = (child("cond"), child("body")) else {
            return false;
        };
        if !child("init").is_none_or(|v| self.stmt(v, depth + 1)) || !self.expr(cond, depth + 1) {
            return false;
        }
        let start = self.flags.facts;
        let guard = self.guard_name(cond);
        if let Some((value, polarity)) =
            guard.and_then(|(name, polarity)| Some((self.literal_parameter(name)?, polarity)))
        {
            let arm = if value == polarity { Some(body) } else { child("else") };
            return arm.is_none_or(|v| self.scoped_stmt(v, depth + 1));
        }
        let guard = guard.and_then(|(name, polarity)| {
            let bit = self.flag_bit(name);
            (bit != 0).then_some((bit, polarity))
        });
        let previous_writes = std::mem::take(&mut self.flags.writes);
        let mut writes = previous_writes;
        let mut joined: Option<Facts> = None;
        for (positive, arm) in [(true, Some(body)), (false, child("else"))] {
            self.flags.facts = start;
            if let Some((bit, polarity)) = guard {
                self.flags.facts.assume(bit, polarity == positive);
                if self.flags.facts.yes & self.flags.facts.no != 0 {
                    self.flags.required |= bit;
                    continue;
                }
            }
            self.fallthrough = true;
            self.flags.writes = 0;
            if !arm.is_none_or(|v| self.scoped_stmt(v, depth + 1)) {
                self.flags.invalidate(writes);
                return false;
            }
            writes |= self.flags.writes;
            if self.fallthrough {
                let out = self.flags.facts;
                joined = Some(joined.map_or(out, |f| Facts {
                    yes: f.yes & out.yes,
                    no: f.no & out.no,
                }));
            }
        }
        self.fallthrough = joined.is_some();
        self.flags.facts = joined.unwrap_or_default();
        self.flags.writes = writes;
        true
    }

    pub(super) fn flag_loop(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let child = |key| s.role(at.node, key).map(|node| Ref { node, ..at });
        if s.node(at.node).kind == "Range" {
            if !self.bind_range(at, depth) {
                return false;
            }
        } else if !child("init").is_none_or(|v| self.stmt(v, depth + 1)) {
            return false;
        }
        let Some(body) = child("body") else { return false };
        let entry = self.flags.facts;
        let previous = std::mem::take(&mut self.flags.writes);
        let outer_required = std::mem::take(&mut self.flags.required);
        let mut header = entry;
        // First try the entry facts as an invariant. If the body relies on a fact it can change,
        // check the repeated code once for arbitrary flags. Both visits use
        // the same work budget. No facts learned in the body survive a loop.
        for _ in 0..2 {
            self.flags.facts = header;
            let ok = child("cond").is_none_or(|v| self.expr(v, depth + 1)) && self.scoped_stmt(body, depth + 1);
            self.fallthrough = true;
            // A continue can bypass assignments in the body before the post.
            self.flags.facts = header;
            self.flags.facts.forget(self.flags.writes);
            if !ok || !child("post").is_none_or(|v| self.stmt(v, depth + 1)) {
                return false;
            }
            // Only a fact used to prune a path can invalidate this proof.
            if header.known() & self.flags.required & self.flags.writes == 0 {
                break;
            }
            header = Facts::default();
        }
        self.flags.facts = entry;
        self.flags.facts.forget(self.flags.writes);
        self.flags.writes |= previous;
        self.flags.required |= outer_required;
        true
    }
}
