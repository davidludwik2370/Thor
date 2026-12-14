//! Structured control flow for ownership summaries. An exit leaves only
//! the blocks between its source and its destination. Back edges must
//! re-establish the header state, independent of the iteration count.
use super::*;

pub(super) enum Edge {
    Break,
    Continue,
    Return(Value),
}
pub(super) struct Exit {
    pub at: Ref,
    pub edge: Edge,
    pub state: State,
}

type Projection = (Vec<(Ref, Kind, Effect)>, Output, [bool; 2]);

impl Proof<'_, '_, '_> {
    pub(super) fn recursive_tail(&mut self, p: Ref, body: Ref, d: usize) -> Option<bool> {
        let s = &self.r.sources[p.file];
        let Some(&tail) = s
            .node(body.node)
            .children
            .iter()
            .rev()
            .find(|n| !comment_group(s, **n))
        else {
            return Some(false);
        };
        let [call] = s.group(tail, "values") else {
            return Some(false);
        };
        let Some(callee) = s.role(*call, "callee") else {
            return Some(false);
        };
        Some(
            s.node(tail).kind == "Return"
                && s.node(*call).kind == "Call"
                && self
                    .shapes
                    .procedure(Ref { node: callee, ..p }, d + 1)
                    .and_then(|decl| self.procedures.get(&decl))
                    == Some(&p),
        )
    }

    pub(super) fn exit(
        &mut self,
        at: Ref,
        st: &mut State,
        edge: Edge,
        exits: &mut Vec<Exit>,
        d: usize,
    ) -> Option<()> {
        // Charge for projecting each exit, including those captured in nested scopes.
        for _ in 0..st.objects.len() {
            self.step(at, d)?;
        }
        exits.push(Exit {
            at,
            edge,
            state: std::mem::take(st),
        });
        Some(())
    }

    // Fold exits by the two possible result values. Unreachable outcomes
    // carry no evidence, and must never erase a previous disagreement.
    pub(super) fn merge_exit(
        &mut self,
        combined: &mut Option<Projection>,
        at: Ref,
        params: Vec<(Ref, Kind, Effect)>,
        output: Output,
        result: Value,
    ) -> Option<()> {
        let possible = [result != Value::Truth(true), result != Value::Truth(false)];
        let Some((prev, old, seen)) = combined else {
            *combined = Some((params, output, possible));
            return Some(());
        };
        if !merge_origins(old, &output) {
            self.gap=Some((at,"Both returns must have compatible ownership. Name all borrowed sources in .return_view or return a whole owner on every exit."));
            return None;
        }
        for ((_, _, a), (_, _, b)) in prev.iter_mut().zip(params) {
            a.read |= b.read;
            a.exclusive |= b.exclusive;
            a.write |= b.write;
            if a.drain != b.drain || a.forwarded != b.forwarded {
                return None;
            }
            if a.consume && b.consume && a.owner != b.owner {
                self.gap = Some((
                    at,
                    "Branches transfer the same allocation to different owners.",
                ));
                return None;
            }
            a.owner = a.owner.or(b.owner);
            let mut used = [None; 2];
            for (mask, e) in [(*seen, *a), (possible, b)] {
                for i in 0..2 {
                    if !mask[i] {
                        continue;
                    }
                    let taken = e.consume && e.when.is_none_or(|value| value == (i == 1));
                    if used[i].replace(taken).is_some_and(|old| old != taken) {
                        self.gap=Some((at,"The same returned flag can leave different ownership states. Check the result on every exit."));
                        return None;
                    }
                }
            }
            a.consume = used.contains(&Some(true));
            a.when = if a.consume && used.contains(&Some(false)) {
                Some(used[1]?)
            } else {
                None
            };
        }
        for i in 0..2 {
            seen[i] |= possible[i];
        }
        Some(())
    }

    pub(super) fn rebind(&mut self, x: Ref, op: &str, value: Value, st: &mut State) -> Option<()> {
        let key = self.r.symbol(x)?;
        let old = *st.names.get(&key)?;
        let next = match (old, value) {
            (a, b) if a.scalar() && b.scalar() && matches!(op, "=" | "+=" | "-=" | "*=") => {
                // Never reuse the old name as a witness for a new value.
                if op == "=" && b != Value::Plain {
                    b
                } else {
                    Value::Flag(Guard::site(x, true))
                }
            }
            (Value::Pack(a), Value::Pack(b)) if op == "=" => {
                // Snapshots share their underlying obligations. Do not drop
                // them when replacing a record or allow a dynamic header copy.
                let (prev, next) = (&st.packs[a], &st.packs[b]);
                if prev.dynamic || next.dynamic || !self.same_record(prev.ty?, next.ty?) {
                    return None;
                }
                value
            }
            (Value::Buffer(a), Value::Buffer(b)) if op == "=" => {
                let src = &st.objects[b.id];
                let dst = &st.objects[a.id];
                if src.rows.is_some()
                    || dst.rows.is_some()
                    || src.dynamic && b.whole
                    || dst.dynamic && a.whole
                    || dst.local_array && !a.whole
                    || dst.place.is_some() && !dst.vacant_slot()
                {
                    return None;
                }
                if (a.id != b.id || !b.whole)
                    && !dst.effect.consume
                    && !dst.vacant_slot()
                    && a.whole
                    && dst.param.is_none()
                    && !st.names.iter().any(|(&other, &v)| other != key && v == old)
                {
                    self.gap=Some((x,"Reassignment would lose a live owner. Release it or move it to another binding first."));
                    return None;
                }
                value
            }
            _ => return None,
        };
        st.names.insert(key, next);
        Some(())
    }

    pub(super) fn short_circuit(&mut self, x: Ref, st: &mut State, d: usize) -> Option<Value> {
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        let left = at(s.role(x.node, "left")?);
        let right = at(s.role(x.node, "right")?);
        let (guard, mut yes, mut no) = self.fork(x, left, st, d)?;
        // Only that edge runs the right operand. Retain possible loan
        // invalidations, but never count optional cleanup as unconditional.
        let taken = if s.node(x.node).op == "&&" {
            &mut yes
        } else {
            &mut no
        };
        self.plain(right, taken, d + 1)?;
        self.merge_names(x, st, &yes, &no, guard, st.loans.len())?;
        self.join(x, st, yes, no, guard)?;
        // The result isn't a witness for either operand's transfer flag.
        Some(Value::Plain)
    }

    pub(super) fn if_flow(
        &mut self,
        x: Ref,
        st: &mut State,
        d: usize,
        exits: &mut Vec<Exit>,
    ) -> Option<bool> {
        self.step(x, d)?;
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        if s.role(x.node, "init").is_some() || s.role(x.node, "label").is_some() {
            return None;
        }
        let (g, mut yes, mut no) = self.fork(x, at(s.role(x.node, "cond")?), st, d)?;
        let first = exits.len();
        let a = self.flow(at(s.role(x.node, "body")?), &mut yes, d + 1, exits)?;
        let b = if let Some(other) = s.role(x.node, "else") {
            if s.node(other).kind == "If" {
                self.if_flow(at(other), &mut no, d + 1, exits)?
            } else {
                self.flow(at(other), &mut no, d + 1, exits)?
            }
        } else {
            true
        };
        for e in &mut exits[first..] {
            if matches!(e.edge, Edge::Return(_)) {
                e.at = x;
            }
        }
        match (a, b) {
            (true, true) => {
                // Two arms initializing the same empty slot can use that
                // identity for their fresh, independent generations.
                for (k, v) in &st.names {
                    let Value::Buffer(slot) = *v else { continue };
                    if !st.objects[slot.id].vacant_slot() || st.objects[slot.id].rows.is_some() {
                        continue;
                    }
                    // An inner join may have already mapped the fresh
                    // owner to the vacant slot. Only retire the placeholder
                    // on an edge that still needs renaming. Never resurrect
                    // a conditional, released or borrowed result.
                    let fresh = |state: &State| {
                        let Some(Value::Buffer(view)) = state.names.get(k) else {
                            return false;
                        };
                        let owner = &state.objects[view.id];
                        view.whole
                            && view.loan.is_none()
                            && !owner.effect.consume
                            && owner.released_when.is_none()
                            && owner.place.is_none()
                            && owner.param.is_none()
                            && !owner.local_array
                            && !owner.dynamic
                            && owner.rows.is_none()
                            && (view.id == slot.id
                                || (view.id >= st.objects.len()
                                    && state.objects[slot.id].vacant_slot()))
                    };
                    if fresh(&yes) && fresh(&no) {
                        st.objects[slot.id].place = None;
                        for branch in [&mut yes, &mut no] {
                            if branch.objects[slot.id].vacant_slot() {
                                branch.objects[slot.id].effect.consume = true;
                            }
                        }
                    }
                }
                self.align(x, st, &mut yes)?;
                self.align(x, st, &mut no)?;
                self.merge_names(x, st, &yes, &no, g, st.loans.len())?;
                self.join(x, st, yes, no, g)?;
            }
            (true, false) => *st = yes,
            (false, true) => *st = no,
            (false, false) => return Some(false),
        }
        Some(true)
    }

    fn merge_names(
        &mut self,
        x: Ref,
        st: &mut State,
        a: &State,
        b: &State,
        guard: Option<Guard>,
        incoming: usize,
    ) -> Option<()> {
        // Only loans created before the split have matching identities on
        // both edges. A prior break may already have added joined loans to
        // the accumulator. A later break's local indices are independent.
        for (i, loan) in st.loans[..incoming].iter_mut().enumerate() {
            loan.invalid = a.loans[i].invalid || b.loans[i].invalid;
        }
        let scalar = |l, r| {
            if l == r {
                l
            } else if let (Value::Truth(yes), Value::Truth(no), Some(g)) = (l, r, guard) {
                if yes != no {
                    Value::Flag(if yes { g } else { g.opposite() })
                } else {
                    l
                }
            } else {
                Value::Plain
            }
        };
        let mut pending = vec![];
        for (key, value) in &mut st.names {
            let left = *a.names.get(key)?;
            let right = *b.names.get(key)?;
            if left.scalar() && right.scalar() {
                *value = scalar(left, right);
                continue;
            }
            if left == right
                && !matches!(left, Value::Pack(i) if i>=st.packs.len())
                && !matches!(left,Value::Buffer(v) if v.id>=st.objects.len() || v.loan.is_some_and(|i|i>=incoming))
            {
                *value = left;
                continue;
            }
            if let (Value::Buffer(l), Value::Buffer(r)) = (left, right) {
                let mut roots = vec![];
                let mut exclusive = false;
                for (state, v) in [(a, l), (b, r)] {
                    if let Some(index) = v.loan {
                        let loan = &state.loans[index];
                        if loan.invalid {
                            return None;
                        }
                        exclusive |= loan.exclusive;
                    }
                    if state.objects[v.id].rows.is_some() {
                        return None;
                    }
                    roots.extend_from_slice(state.roots(&v));
                }
                if roots.iter().all(|&i| i < st.objects.len()) {
                    pending.push((*key, roots, exclusive));
                    continue;
                }
            }
            self.gap=Some((x,"These branches leave different owners in a binding. Finish the transfer in both arms or return it directly."));
            return None;
        }
        for (key, roots, exclusive) in pending {
            let view = st.loan(roots, exclusive)?;
            st.names.insert(key, Value::Buffer(view));
        }
        st.named_value = a.named_value.zip(b.named_value).map(|(l, r)| scalar(l, r));
        Some(())
    }

    // Alpha-rename a freshly replaced local owner to the incoming generation
    // only when every surviving binding agrees. No old alias may be revived.
    fn align(&mut self, at: Ref, head: &State, edge: &mut State) -> Option<()> {
        let n = head.objects.len();
        let mut renamed = HashMap::new();
        for (k, v) in &head.names {
            let (Value::Buffer(old), Some(Value::Buffer(new))) = (*v, edge.names.get(k).copied())
            else {
                continue;
            };
            if new.id < n || !new.whole || !old.whole {
                continue;
            }
            let before = &head.objects[old.id];
            let after = &edge.objects[old.id];
            let replacement = &edge.objects[new.id];
            if before.param.is_some()
                || before.place.is_some()
                || before.effect.consume
                || before.rows.is_some()
                || !after.effect.consume
                || replacement.param.is_some()
                || replacement.rows.is_some()
                || replacement.place.is_some()
                || replacement.released_when.is_some()
                || replacement.effect.consume
            {
                continue;
            }
            if renamed
                .insert(new.id, old.id)
                .is_some_and(|id| id != old.id)
            {
                return None;
            }
        }
        if renamed.is_empty() {
            return Some(());
        }
        let old: HashSet<_> = renamed.values().copied().collect();
        if old.len() != renamed.len() {
            return None;
        }
        // Never rename a live generation under an aggregate snapshot.
        // The field may still hold an alias of the previous owner.
        if edge.packs.iter().flat_map(|p| &p.items).any(|(_,v)|matches!(v,Value::Buffer(b) if old.contains(&b.id)||renamed.contains_key(&b.id))){return None}
        for value in edge.names.values_mut() {
            if let Value::Buffer(v) = value {
                if old.contains(&v.id) {
                    self.gap=Some((at,"An alias of the previous owner would survive replacement. Rebind it before the next iteration."));
                    return None;
                }
                if let Some(&id) = renamed.get(&v.id) {
                    v.id = id;
                }
            }
        }
        for loan in &mut edge.loans {
            if loan
                .roots
                .iter()
                .any(|id| old.contains(id) || renamed.contains_key(id))
            {
                loan.invalid = true;
            }
        }
        for (new, old) in renamed {
            edge.objects.swap(new, old);
        }
        Some(())
    }

    // The for-clause admits only a scalar initializer and scalar post.
    fn counter(&mut self, x: Ref, st: &mut State, d: usize, init: bool) -> Option<Option<usize>> {
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        let n = s.node(x.node);
        let count = st.objects.len();
        if init
            && n.kind == "Declaration"
            && n.mutable
            && plain_local_attributes(s, x.node)
            && crate::scoped::names(s, x.node).is_empty()
            && s.role(x.node, "type").is_none()
        {
            let ([name], [expr]) = (s.group(x.node, "names"), s.group(x.node, "values")) else {
                return None;
            };
            self.plain(at(*expr), st, d + 1)?;
            if count != st.objects.len() {
                return None;
            }
            let key = self.r.symbol(at(*name))?;
            st.names.insert(key, Value::Plain);
            return Some(Some(key));
        }
        if n.kind != "Assignment" {
            return None;
        }
        let ([lhs], [rhs]) = (s.group(x.node, "lhs"), s.group(x.node, "rhs")) else {
            return None;
        };
        if s.node(*lhs).kind != "Ident" || !st.names.get(&self.r.symbol(at(*lhs))?)?.scalar() {
            return None;
        }
        self.plain(at(*rhs), st, d + 1)?;
        if count != st.objects.len() {
            return None;
        }
        self.rebind(at(*lhs), &n.op, Value::Plain, st)?;
        Some(None)
    }

    pub(super) fn loop_flow(
        &mut self,
        x: Ref,
        st: &mut State,
        d: usize,
        exits: &mut Vec<Exit>,
    ) -> Option<bool> {
        self.step(x, d)?;
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        let n = s.node(x.node);
        let body = at(s.role(x.node, "body")?);
        if !n.op.is_empty()
            || n.data["by_ptr"] == true
            || ["label", "value_type", "index_type"]
                .iter()
                .any(|k| s.role(x.node, k).is_some())
        {
            return None;
        }
        let mut locals = vec![];
        if let Some(i) = s.role(x.node, "init") {
            if let Some(id) = self.counter(at(i), st, d + 1, true)? {
                locals.push(id);
            }
        }
        let mut iterated = None;
        if n.kind == "Range" {
            let expr = s.role(x.node, "expr")?;
            let names = s.group(x.node, "names");
            let e = s.node(expr);
            if e.kind == "Binary" && matches!(e.op.as_str(), "..<" | "..=") {
                let hi = s.role(expr, "right")?;
                if s.node(hi).kind == "Call"
                    && self.r.native_builtin(at(s.role(hi, "callee")?), "len")
                    && s.group(hi, "args")
                        .first()
                        .and_then(|arg| self.binding(at(*arg), st))
                        .is_some_and(
                            |v| matches!(v,Value::Buffer(v) if st.objects[v.id].rows.is_some()),
                        )
                {
                    self.rows(x, st, d)?;
                    return Some(true);
                }
                if names.len() != 1 {
                    return None;
                }
                for key in ["left", "right"] {
                    self.plain(at(s.role(expr, key)?), st, d + 1)?;
                }
            } else {
                if !(1..=2).contains(&names.len()) {
                    return None;
                }
                let v = self.header(at(expr), st, d + 1)?;
                if st.objects[v.id].rows.is_some() {
                    // The row recognizer evaluates only stable table headers.
                    if self.binding(at(expr), st) != Some(Value::Buffer(v)) {
                        return None;
                    }
                    self.rows(x, st, d)?;
                    return Some(true);
                }
                st.read(v)?;
                iterated = Some(st.borrow(&[v], false)?);
            }
            for &name in names {
                if s.node(name).kind != "Ident" {
                    return None;
                }
                if s.text(name) != "_" {
                    let k = self.r.symbol(at(name))?;
                    st.names.insert(k, Value::Plain);
                    locals.push(k);
                }
            }
        }
        let post = s.role(x.node, "post").map(at);
        let cond = s.role(x.node, "cond").map(at);
        let zero = n.kind == "Range" || cond.is_some();

        // Forget variant scalar predicates at the header. A flag from a
        // previous iteration must not discharge this iteration's transfer.
        let mut changed = HashSet::new();
        for i in x.node.0 + 1..s.nodes.len() {
            let id = NodeId(i);
            if !n.span.contains(s.node(id).span) {
                break;
            }
            if s.node(id).kind != "Assignment" {
                continue;
            }
            for &lhs in s.group(id, "lhs") {
                if s.node(lhs).kind == "Ident" {
                    if let Some(k) = self.r.symbol(at(lhs)) {
                        if st.names.get(&k).is_some_and(|v| v.scalar()) {
                            st.names.insert(k, Value::Plain);
                            changed.insert(k);
                        }
                        if st.named_result == Some(k) {
                            st.named_value = None;
                        }
                    }
                }
            }
        }
        // Compute a post-fixed point, never unroll to a runtime trip count.
        // A change in a list's fill state, outstanding obligation or loan
        // validity must also be checked at the *start* of the next pass.
        // Each pass consumes the same shared structural work budget.
        loop {
            self.step(x, d)?;
            for _ in 0..st.names.len() + st.objects.len() + st.loans.len() {
                self.step(x, d)?;
            }
            if let Some(c) = cond {
                let before = st.objects.len();
                let loans = st.loans.len();
                self.plain(c, st, d + 1)?;
                if before != st.objects.len() {
                    return None;
                }
                st.loans.truncate(loans);
            }
            let mut iteration = st.clone();
            let mut paths = vec![];
            if self.flow(body, &mut iteration, d + 1, &mut paths)? {
                paths.push(Exit {
                    edge: Edge::Continue,
                    state: iteration,
                    at: body,
                });
            }
            let mut retry = false;
            for path in &mut paths {
                if !matches!(path.edge, Edge::Continue) {
                    continue;
                }
                let edge = &mut path.state;
                if let Some(p) = post {
                    self.counter(p, edge, d + 1, false)?;
                }
                if let Some(v) = iterated {
                    if edge.read(v).is_none() {
                        self.gap=Some((path.at,"The loop still needs its source on the next iteration. Do not release, grow or exclusively borrow it during traversal."));
                        return None;
                    }
                }
                self.align(x, st, edge)?;
                retry |= self.invariant(path.at, st, edge, &changed, &locals, d)?;
            }
            if retry {
                continue;
            }
            let mut merged = zero.then(|| st.clone());
            for path in paths {
                match path.edge {
                    Edge::Continue => (),
                    Edge::Return(_) => exits.push(path),
                    Edge::Break => {
                        let mut edge = path.state;
                        // Two unconditional breaks may have different local
                        // histories. Keep only objects visible at the header.
                        if !zero {
                            self.align(x, st, &mut edge)?;
                            if edge.names.values().any(|val|matches!(val,Value::Pack(i) if *i>=st.packs.len()) || matches!(val,Value::Buffer(v)
                                if v.id>=st.objects.len() || v.loan.is_some_and(|i|i>=st.loans.len())))
                                || edge.objects[st.objects.len()..].iter().any(|o|o.released_when.is_some() ||
                                    !(o.effect.consume || o.local_array || o.vacant_slot())) {return None}
                            edge.objects.truncate(st.objects.len());
                            edge.loans.truncate(st.loans.len());
                        }
                        if let Some(prev) = &mut merged {
                            self.align(x, prev, &mut edge)?;
                            let snapshot = prev.clone();
                            self.merge_names(x, prev, &snapshot, &edge, None, st.loans.len())?;
                            self.join(x, prev, snapshot, edge, None)?;
                        } else {
                            merged = Some(edge);
                        }
                    }
                }
            }
            let Some(mut state) = merged else {
                return Some(false);
            };
            for key in locals {
                state.names.remove(&key);
            }
            *st = state;
            return Some(true);
        }
    }

    // A cursor may advance without changing owner, loan or guard identity.
    // Compare every leaf, never just the record type or its first field.
    fn same_snapshot(
        &mut self,
        at: Ref,
        head: &State,
        edge: &State,
        a: Value,
        b: Value,
        d: usize,
    ) -> Option<()> {
        self.step(at, d)?;
        match (a, b) {
            (Value::Pack(i), Value::Pack(j)) => {
                let l = &head.packs[i];
                let r = &edge.packs[j];
                if !self.same_record(l.ty?, r.ty?) || l.items.len() != r.items.len() {
                    return None;
                }
                for ((x, v), (y, w)) in l.items.iter().zip(&r.items) {
                    if x != y {
                        return None;
                    }
                    self.same_snapshot(at, head, edge, *v, *w, d + 1)?;
                }
                Some(())
            }
            _ if a == b => Some(()),
            _ => None,
        }
    }

    fn invariant(
        &mut self,
        at: Ref,
        head: &mut State,
        edge: &State,
        changed: &HashSet<usize>,
        locals: &[usize],
        d: usize,
    ) -> Option<bool> {
        let incompatible = || {
            (at,"The loop does not preserve ownership. Check that each iteration cleans up its allocations, keeps live inputs valid and resolves transfers before continuing.")
        };
        for (k, v) in &head.names {
            if !locals.contains(k)
                && !changed.contains(k)
                && edge.names.get(k) != Some(v)
                && (!matches!(v, Value::Pack(_))
                    || self
                        .same_snapshot(at, head, edge, *v, *edge.names.get(k)?, d)
                        .is_none())
            {
                self.gap = Some(incompatible());
                return None;
            }
        }
        if head.named_value != edge.named_value {
            return None;
        }
        let mut retry = false;
        for (a, b) in head.loans.iter_mut().zip(&edge.loans) {
            retry |= b.invalid && !a.invalid;
            a.invalid |= b.invalid;
        }
        for (a, b) in head.objects.iter_mut().zip(&edge.objects) {
            self.step(at, d)?;
            if a.effect.consume != b.effect.consume
                || a.released_when != b.released_when
                || a.effect.owner != b.effect.owner
                || a.effect.forwarded != b.effect.forwarded
                || a.listening != b.listening
                || a.pending_results != b.pending_results
                || a.rows != b.rows
                || a.effect.drain != b.effect.drain
            {
                self.gap = Some(incompatible());
                return None;
            }
            if a.place != b.place {
                let (Some(pa), Some(pb)) = (&mut a.place, b.place) else {
                    return None;
                };
                if pa.kind == Destination::Slot || pa.kind != pb.kind || a.rows != Some(Rows::Full)
                {
                    self.gap = Some(incompatible());
                    return None;
                }
                retry |= pa.fill != Fill::Full;
                pa.fill = Fill::Full;
            }
            let before = a.effect;
            a.effect.exclusive |= b.effect.exclusive;
            a.effect.read |= b.effect.read;
            a.effect.scoped_read |= b.effect.scoped_read;
            a.effect.write |= b.effect.write;
            retry |= a.param.is_some() && a.effect != before
                || a.obligation.is_none() && b.obligation.is_some();
            a.obligation = a.obligation.or(b.obligation);
        }
        if let Some(obj) = edge.objects[head.objects.len()..].iter().find(|o| {
            o.released_when.is_some() || !(o.effect.consume || o.vacant_slot() || o.local_array)
        }) {
            self.gap=Some((obj.obligation.unwrap_or(at),"Each iteration must release or transfer every local allocation before continuing. Check the conditional transfer and cleanup paths."));
            return None;
        }
        Some(retry)
    }
}

// Merge each path independently. Joining with an owner or a differently
// shaped result must fail, even when the other fields agree.
fn merge_origins(dst: &mut Output, src: &Output) -> bool {
    match (dst, src) {
        (Output::From(a, whole), Output::From(b, w)) => {
            a.extend_from_slice(b);
            a.sort_unstable();
            a.dedup();
            *whole &= *w && a.len() == 1;
            true
        }
        (Output::Tuple(a), Output::Tuple(b)) => {
            a.len() == b.len() && a.iter_mut().zip(b).all(|(x, y)| merge_origins(x, y))
        }
        (Output::Record(t, a), Output::Record(u, b)) => {
            t == u
                && a.len() == b.len()
                && a.iter_mut()
                    .zip(b)
                    .all(|((x, m), (y, n))| x == y && merge_origins(m, n))
        }
        (a, b) => a == b,
    }
}
