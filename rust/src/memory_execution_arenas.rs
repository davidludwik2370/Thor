//! The allocator is inherited at calls and restored at lexical scope exit.
//! Allocation identities carry the arena generation current at allocation.
//! Reset and destroy are O(1), including when aliases live in other frames.
use super::*;

#[derive(Default)]
pub(super) struct Arenas {
    pub(super) ambient: Option<usize>,
    generations: Vec<State>,
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Empty,
    Live(usize),
    Destroyed(usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Region {
    arena: usize,
    generation: usize,
}
impl Arenas {
    pub(super) fn declare(&mut self) -> usize {
        let id = self.generations.len();
        self.generations.push(State::Empty);
        id
    }
    pub(super) fn current(&self, id: usize) -> Option<Region> {
        match self.generations[id] {
            State::Live(generation) => Some(Region {
                arena: id,
                generation,
            }),
            _ => None,
        }
    }
    pub(super) fn valid(&self, region: Region) -> bool {
        self.generations[region.arena] == State::Live(region.generation)
    }
}
impl Execution<'_, '_> {
    // Record the owner selected at allocation, not the allocator current at
    // return. Multiple allocations at one site may belong to different arenas.
    pub(super) fn observe_allocation(&mut self, site: Ref, region: Option<Region>) {
        if !self.coverage.reclaimed.is_empty() && self.coverage.reclaimed.contains_key(&site) {
            self.arena_allocations.insert((site, region.map(|r| r.arena)));
        }
    }
    pub(in crate::memory_verdict) fn finish_arena_allocations(&mut self) {
        self.finish_maps();
        for &(site, id) in &self.heap_cleanup {
            let released = match id {
                HeapOwner::Slice(i) => self.allocations[i].freed,
                HeapOwner::Record(i) => !self.record_live(i),
            };
            self.coverage.reclaimed.observe(site, released);
            self.coverage.checked(site);
        }
        for &(site, arena) in &self.arena_allocations {
            let destroyed = arena.is_some_and(|id| matches!(self.arenas.generations[id], State::Destroyed(_)));
            self.coverage.reclaimed.observe(site, destroyed);
            self.coverage.checked(site);
        }
    }
    pub(super) fn arena_operand(
        &self,
        call: Ref,
        member: &str,
        frame: &Frame,
    ) -> Option<(String, usize)> {
        if self.kind(call) != "Call" {
            return None;
        }
        let target = self.role(call, "callee")?;
        if self.text(target).rsplit('.').next() != Some(member)
            || self.r.library_member(target, "core:mem/virtual").as_deref() != Some(member)
        {
            return None;
        }
        let [arg] = self.s(call).group(call.node, "args") else {
            return None;
        };
        let arg = Ref { node: *arg, ..call };
        if self.kind(arg) != "Unary" || self.s(arg).node(arg.node).op != "&" {
            return None;
        }
        let name = self.role(arg, "expr")?;
        if self.kind(name) != "Ident" {
            return None;
        }
        let Value::Arena(id) = frame.get(self.text(name))? else {
            return None;
        };
        Some((self.text(name).into(), *id))
    }
    pub(super) fn arena_init(&mut self, at: Ref, frame: &Frame) -> Result<bool> {
        let shorthand = self.kind(at) == "OrPanic";
        let Some((_, id)) = self
            .role(at, if shorthand { "expr" } else { "x" })
            .and_then(|x| self.arena_operand(x, "arena_init_growing", frame))
        else {
            return Ok(false);
        };
        if !shorthand {
            let y = self.field(at, "y")?;
            if self.kind(y) != "Call"
                || !self
                    .role(y, "callee")
                    .is_some_and(|c| self.r.native_builtin(c, "panic"))
                || !matches!(self.s(y).group(y.node,"args"), [msg] if self.s(y).node(*msg).kind=="Literal" && self.s(y).node(*msg).op=="string")
            {
                return Ok(false);
            }
        }
        // Never recycle a generation on reinitialization.
        self.arenas.generations[id] = match self.arenas.generations[id] {
            State::Empty => State::Live(0),
            State::Destroyed(previous) => State::Live(previous + 1),
            State::Live(_) => return Err(self.gap(
                at, "Reinitializing an arena needs a proof for its old backing.",
            )),
        };
        Ok(true)
    }
    pub(super) fn end_arena(&mut self, at: Ref, id: usize, destroy: bool) -> Result<()> {
        let State::Live(generation) = self.arenas.generations[id] else {
            return Err(self.gap(
                at,
                "Cannot establish that this arena is initialized at teardown.",
            ));
        };
        self.arenas.generations[id] = if destroy {
            State::Destroyed(generation)
        } else {
            State::Live(generation + 1)
        };
        self.record(
            at,
            format!(
                "{} arena {} and invalidate its outstanding allocations.",
                if destroy { "Destroy" } else { "Reset" },
                id + 1
            ),
        );
        Ok(())
    }
    // Accept an optional label only when it names this exact formal. A
    // different field (in particular loc) must not act as an allocator.
    pub(super) fn argument_for(&self, arg: Ref, name: &str) -> Option<Ref> {
        if self.kind(arg) != "FieldValue" { return Some(arg); }
        let field = self.role(arg, "field")?;
        if self.kind(field) != "Ident" || self.text(field) != name { return None; }
        self.role(arg, "value")
    }
    pub(super) fn allocator_slot(&self, at: Ref) -> bool {
        self.kind(at) == "Selector"
            && self
                .role(at, "field")
                .is_some_and(|f| self.text(f) == "allocator")
            && self.role(at, "expr").is_some_and(|e| {
                matches!(self.kind(e), "Implicit" | "Ident")
                    && self.text(e) == "context"
                    && self.r.symbol(e).is_none()
            })
    }
    // Only recognize selections that cannot run arbitrary code. Omitting
    // the allocator and spelling out context.allocator both inherit the
    // caller's current region, including its current generation.
    pub(super) fn slice_region(
        &self, site: Ref, arg: Option<Ref>, frame: &Frame,
    ) -> Result<Option<Region>> {
        let selected = if let Some(arg) = arg {
            let value = self.argument_for(arg, "allocator")
                .ok_or_else(|| self.gap(arg, "Expected the allocation's allocator argument."))?;
            if self.allocator_slot(value) {
                self.arenas.ambient
            } else {
                let (_, id) = self.arena_operand(value, "arena_allocator", frame)
                    .ok_or_else(|| self.gap(value, "This explicit allocator needs a lifetime contract."))?;
                Some(id)
            }
        } else {
            self.arenas.ambient
        };
        self.allocation_region(site, selected)
    }
    pub(super) fn allocation_region(&self, a: Ref, id: Option<usize>) -> Result<Option<Region>> {
        id.map(|id| {
            self.arenas
                .current(id)
                .ok_or_else(|| self.gap(a, "The selected allocator's arena is no longer live."))
        })
        .transpose()
    }
}
