//! One representative for a whole array of thread handles. The index is
//! universally quantified. No reuse for incomplete fills, aliases, differing
//! bounds, detached workers, partial joins, or conditional destruction.
use super::*;
use crate::memory_verdict::partitions;
#[derive(Clone, Copy)]
pub(super) struct Group {
    join: Ref,
    destroy: Ref,
    spawn: Ref,
    fallback: Option<Ref>,
}
impl Group {
    pub(super) fn has_fallback(self) -> bool {
        self.fallback.is_some()
    }
}
impl Analysis<'_, '_> {
    fn batch_bound(&mut self, f: &Frame, slot: Ref, bound: Ref) -> Option<Ref> {
        let s = &self.r.sources[slot.file];
        let sym = &self.r.symbols[self.r.symbol(slot)?];
        let decl = sym.reference;
        if sym.reference.file != slot.file
            || s.node(slot.node).kind != "Ident"
            || s.node(decl.node).kind != "Declaration"
            || s.group(decl.node, "names").len() != 1
        {
            return None;
        }
        let n = if let Some(value) = sym.value {
            let value = Ref {
                node: value,
                ..slot
            };
            let [_, size]: [Ref; 2] = self.group(value, "args").try_into().ok()?;
            if !self
                .role(value, "callee")
                .is_some_and(|c| self.r.native_builtin(c, "make"))
                || !matches!(base(&self.typ(slot, f)), Type::Slice(_))
            {
                return None;
            }
            size
        } else {
            Ref {
                node: s.role(sym.annotation?, "len")?,
                ..slot
            }
        };
        let same = match (
            self.r.constant_value(n, &f.bindings, None),
            self.r.constant_value(bound, &f.bindings, None),
        ) {
            (Some(Constant::Integer(a)), Some(Constant::Integer(b))) => a == b,
            _ => {
                self.kind(n) == "Ident"
                    && self.kind(bound) == "Ident"
                    && self.r.symbol(n).is_some_and(|id| {
                        let b = &self.r.symbols[id];
                        b.constant || b.immutable || b.parameter
                    })
                    && self.symbol(n) == self.symbol(bound)
            }
        };
        same.then_some(decl)
    }
    pub(super) fn worker_group(&mut self, f: &Frame, at: Ref) -> Option<Group> {
        if self.kind(at) != "Range" {
            return None;
        }
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let group = partitions::dispatch(self.r, at)?;
        if !partitions::failure_path(self.r, &group)
            || !crate::parallelcompile::known_callback(self.r, group.callback)
        {
            return None;
        }
        let handles = group.handles;
        let output = group.rows;
        let bound = group.bound;
        let setup = group.setup.map(|x| x.node);
        let owner = self.symbol(handles)?;
        let spawn = group.launch;
        let args = self.group(spawn, "args");
        let scalars = &args[1..args.len() - 1];
        let launch = self.batch_bound(f, handles, bound)?;
        let out = self.batch_bound(f, output, bound)?;
        let scope = s.node(at.node).parent?;
        if s.node(scope).kind != "Block"
            || launch == out
            || s.node(launch.node).parent != Some(scope)
            || s.node(out.node).parent != Some(scope)
        {
            return None;
        }
        // No effectful argument construction or control transfer may be
        // elided on another iteration.
        if scalars
            .iter()
            .any(|&arg| self.kind(arg) == "FieldValue" || !self.typ(arg, f).numeric())
        {
            return None;
        }
        let mut allowance = MAX_STEPS;
        for v in setup.into_iter().chain(scalars.iter().map(|v| v.node)) {
            if s.descendants(v).chain([v]).any(|n| {
                allowance = allowance.saturating_sub(1);
                allowance == 0
                    || (s.node(n).kind == "Unary" && s.node(n).op == "&")
                    || !matches!(
                        s.node(n).kind.as_str(),
                        "Declaration"
                            | "Ident"
                            | "Literal"
                            | "Paren"
                            | "Ternary"
                            | "Binary"
                            | "Unary"
                    ) && !(s.node(n).kind == "Call"
                        && s.role(n, "callee").is_some_and(|c| {
                            self.r.native_builtin(r(c), s.text(c)) && self.r.type_of(r(n)).numeric()
                        }))
            }) {
                return None;
            }
        }
        let siblings = &s.node(scope).children;
        let pos = siblings.iter().position(|n| *n == at.node)?;
        let start = siblings
            .iter()
            .position(|n| *n == launch.node || *n == out.node)?;
        if start >= pos
            || !siblings[start..pos].contains(&out.node)
            || !siblings[start..pos].contains(&launch.node)
        {
            return None;
        }
        for &n in &siblings[start..pos] {
            if n == out.node || n == launch.node || s.node(n).kind == "CommentGroup" {
                continue;
            }
            if s.node(n).kind != "Defer" || siblings[pos - 1] != n {
                return None;
            }
        }
        let join = r(*siblings.get(pos + 1)?);
        let guarded = partitions::guarded_sweep(self.r, join, handles, "join");
        let read = if let Some(read) = guarded {
            read
        } else {
            if group.fallback.is_some() {
                return None;
            }
            let call = self.role(join, "expr")?;
            if self.kind(join) != "ExpressionStatement"
                || self
                    .r
                    .library_member(self.role(call, "callee")?, "core:thread")?
                    .as_str()
                    != "join_multiple"
            {
                return None;
            }
            if !crate::privileges::verified_library(
                self.r,
                self.role(call, "callee")?,
                "core:thread",
            ) {
                return None;
            }
            let [slice] = s.group(call.node, "args") else {
                return None;
            };
            if s.node(*slice).kind != "Slice"
                || s.role(*slice, "low").is_some()
                || s.role(*slice, "high").is_some()
            {
                return None;
            }
            let read = r(s.role(*slice, "expr")?);
            if self.symbol(read) != Some(owner) || !s.node(call.node).spans.contains_key("ellipsis")
            {
                return None;
            }
            read
        };
        let mut found = None;
        let mut deletion = None;
        for node in s.descendants(scope) {
            allowance = allowance.checked_sub(1)?;
            if s.node(node).kind != "Ident" {
                continue;
            }
            let v = r(node);
            if v == handles || v == owner || v == read || self.symbol(v) != Some(owner) {
                continue;
            }
            // failure_path already validated the only additional handle
            // read as the nil test of this exact iteration's handle.
            if group
                .fallback
                .is_some_and(|v| s.ancestors(node).any(|p| p == v.node))
            {
                continue;
            }
            let p = r(s.node(node).parent?);
            if self.kind(p) == "Call"
                && self
                    .role(p, "callee")
                    .is_some_and(|c| self.r.native_builtin(c, "delete"))
            {
                let expr = s.node(p.node).parent?;
                if s.node(expr).kind != "ExpressionStatement"
                    || deletion.replace(s.node(expr).parent?).is_some()
                {
                    return None;
                }
                continue;
            }
            if self.kind(p) != "Range" || self.role(p, "expr") != Some(v) || found.is_some() {
                return None;
            }
            if guarded.is_some() {
                partitions::guarded_sweep(self.r, p, handles, "destroy")?;
            } else {
                let [item] = s.group(p.node, "names") else {
                    return None;
                };
                let mut st = self.role(p, "body")?;
                if self.kind(st) == "Block" {
                    let [single] = s.node(st.node).children.as_ref() else {
                        return None;
                    };
                    st = r(*single);
                }
                let dispose = self.role(st, "expr")?;
                let [arg] = s.group(dispose.node, "args") else {
                    return None;
                };
                if self.kind(st) != "ExpressionStatement"
                    || self
                        .r
                        .library_member(self.role(dispose, "callee")?, "core:thread")?
                        .as_str()
                        != "destroy"
                    || !crate::privileges::verified_library(
                        self.r,
                        self.role(dispose, "callee")?,
                        "core:thread",
                    )
                    || self.symbol(r(*arg)) != Some(r(*item))
                {
                    return None;
                }
            }
            let block = s.node(p.node).parent?;
            if s.node(block).kind != "Block" || s.node(block).children.first() != Some(&p.node) {
                return None;
            }
            let defer = s.node(block).parent?;
            if s.node(defer).kind != "Defer"
                || s.node(defer).parent != Some(scope)
                || (s.node(defer).span.start > s.node(at.node).span.start
                    && siblings.get(pos + 2) != Some(&defer))
            {
                return None;
            }
            found = Some(p);
        }
        let destroy = found?;
        if deletion.is_some() && deletion != s.node(destroy.node).parent {
            return None;
        }
        Some(Group {
            join,
            destroy,
            spawn,
            fallback: group.fallback,
        })
    }
    // Success and synchronous fallback run the same worker exactly
    // once. Its checked reference effects are applied at the join. Do
    // not merge a second call into the launched worker's row. Retain
    // ordinary analysis with an opaque target or a custom caller context.
    pub(super) fn represented_fallback(&self, f: &Frame, state: &State, at: Ref) -> bool {
        let Some((id, g)) = self.batch_fallback else {
            return false;
        };
        if id != f.id
            || g.fallback != Some(at)
            || state.allocator != Allocator::Unknown
            || state.temp_allocator != Allocator::Temporary(0)
            || state.random_generator.is_some()
        {
            return false;
        }
        self.ids.get(&(f.id, g.spawn, 1)).is_some_and(|&i| {
            state.workers.get(&Place::root(i)).is_some_and(|w| {
                w.phase == 2 && w.task.safe && !w.detached && !w.opaque && w.task.at == g.spawn
            })
        })
    }
    pub(super) fn register_group(&mut self, f: &Frame, state: &State, group: Group) -> bool {
        let Some(&id) = self.ids.get(&(f.id, group.spawn, 1)) else {
            return false;
        };
        let place = Place::root(id);
        if !state
            .workers
            .get(&place)
            .is_some_and(|w| w.phase == 2 && w.task.safe && !w.detached && !w.opaque)
        {
            return false;
        }
        self.batch_ops
            .insert((f.id, group.join), (place.clone(), false));
        self.batch_ops.insert((f.id, group.destroy), (place, true));
        true
    }
}
