//! Partition freshly allocated storage before granting a worker a mutable
//! address. No alias, control transfer or earlier write may intervene.
use super::super::partitions::{self, Dispatch};
use super::*;

struct Storage {
    element: Ref,
    heap: bool,
}

impl Check<'_, '_> {
    fn partition_storage(
        &mut self,
        decl: Ref,
        array: Ref,
        bound: Ref,
        depth: usize,
    ) -> Option<Storage> {
        let s = &self.r.sources[decl.file];
        let r = |node| Ref { node, ..decl };
        let [name] = s.group(decl.node, "names") else {
            return None;
        };
        if s.node(decl.node).kind != "Declaration"
            || s.node(*name).kind != "Ident"
            || !(s.node(decl.node).mutable || s.node(decl.node).immutable)
            || !plain_local_attributes(s, decl.node)
            || !crate::scoped::names(s, decl.node).is_empty()
            || self.r.symbol(array)? != self.r.symbol(r(*name))?
        {
            return None;
        }
        let (ty, count, heap) = match (s.role(decl.node, "type"), s.group(decl.node, "values")) {
            (Some(t), []) => (t, s.role(t, "len")?, false),
            (None, [v])
                if s.node(*v).kind == "Call"
                    && self.r.native_builtin(r(s.role(*v, "callee")?), "make") =>
            {
                let [t, count] = s.group(*v, "args") else {
                    return None;
                };
                if s.role(*t, "len").is_some() {
                    return None;
                }
                (*t, *count, true)
            }
            _ => return None,
        };
        if s.node(ty).kind != "ArrayType" || !s.node(ty).op.is_empty() {
            return None;
        }
        let same = if s.node(count).kind == "Ident" && s.node(bound.node).kind == "Ident" {
            let id = self.r.symbol(r(count))?;
            let sym = &self.r.symbols[id];
            self.r.symbol(bound) == Some(id) && (sym.immutable || sym.parameter || sym.constant)
        } else {
            self.shapes.untyped_integer(r(count), depth + 1)?
                == self.shapes.untyped_integer(bound, depth + 1)?
        };
        if !same || !self.required_expr(r(count), depth + 1) {
            return None;
        }
        Some(Storage {
            element: r(s.role(ty, "elem")?),
            heap,
        })
    }
    // A launch can overlap any earlier iteration. Restrict its setup and
    // value arguments to pure numeric expressions over the caller and index.
    fn launch_value(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let n = s.node(at.node);
        match n.kind.as_str() {
            "Ident" | "Literal" => {
                self.local(at, Local::Scalar) || self.shapes.literal(at, depth + 1)
            }
            "Binary" | "Ternary" | "Paren" | "Unary" if n.op != "&" => n
                .children
                .iter()
                .all(|&c| self.launch_value(r(c), depth + 1)),
            "Call" => {
                matches!(s.group(at.node,"args"),[a] if s.role(at.node,"callee").is_some_and(|v|values::number(self.r,r(v))) && self.launch_value(r(*a),depth+1))
            }
            _ => false,
        }
    }
    fn launch_inputs(&mut self, group: &Dispatch, depth: usize) -> bool {
        let s = &self.r.sources[group.index.file];
        let r = |node| Ref {
            node,
            ..group.index
        };
        let mark = self.declared.len();
        let ok = self.bind(s.text(group.index.node), Local::Scalar)
            && group.setup.is_none_or(|at| {
                let ([name], [v]) = (s.group(at.node, "names"), s.group(at.node, "values")) else {
                    return false;
                };
                s.node(*name).kind == "Ident"
                    && plain_local_attributes(s, at.node)
                    && crate::scoped::names(s, at.node).is_empty()
                    && s.role(at.node, "type").is_none()
                    && self.launch_value(r(*v), depth + 1)
                    && self.bind(s.text(*name), Local::Scalar)
            })
            && {
                let args = s.group(group.launch.node, "args");
                args[1..args.len() - 1]
                    .iter()
                    .all(|&v| self.launch_value(r(v), depth + 1))
            };
        self.restore(mark);
        ok
    }
    fn partition(
        &mut self,
        first: Ref,
        second: Ref,
        group: &Dispatch,
        depth: usize,
    ) -> Option<(Storage, Storage)> {
        let s = &self.r.sources[first.file];
        let r = |node| Ref { node, ..first };
        let (hd, rd) = if self.r.symbols[self.r.symbol(group.handles)?].reference == first {
            (first, second)
        } else {
            (second, first)
        };
        if self.locals.contains_key(s.text(group.rows.node))
            || self.locals.contains_key(s.text(group.handles.node))
        {
            return None;
        }
        let h = self.partition_storage(hd, group.handles, group.bound, depth + 1)?;
        let ty = self.partition_storage(rd, group.rows, group.bound, depth + 1)?;
        if s.node(h.element.node).kind != "PointerType"
            || self
                .r
                .library_member(r(s.role(h.element.node, "elem")?), "core:thread")
                .as_deref()
                != Some("Thread")
            || !self.launch_inputs(group, depth + 1)
        {
            return None;
        }
        Some((h, ty))
    }
}

impl Check<'_, '_> {
    pub(super) fn joined_result(&mut self, call: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[call.file];
        if !self.thread || s.node(call.node).kind != "Call" {
            return None;
        }
        let target = self.called_body(call, depth + 1)?;
        let src = &self.r.sources[target.file];
        let sig = src.role(target.node, "type")?;
        let [field] = src.node(src.role(sig, "results")?).children.as_ref() else {
            return None;
        };
        if src.role(*field, "default").is_some()
            || !src.group(*field, "attributes").is_empty()
            || src
                .group(*field, "names")
                .iter()
                .any(|&id| src.names.get(src.node(id).name) != "_")
        {
            return None;
        }
        let map = Ref {
            node: src.role(*field, "type")?,
            ..target
        };
        if !matches!(src.node(map.node).kind.as_str(), "Ident" | "MapType") {
            return None;
        }
        self.inline_map(map, depth + 1)?;
        if !self.check_helper(
            target,
            s.group(call.node, "args"),
            call,
            depth + 1,
            Some(Results::FreshMap),
        ) {
            return None;
        }
        // The header is copied out of the group. Its storage may have
        // grown in a different thread, with no local allocation expression
        // for the procedure-level leak check to follow.
        let decl = s.node(call.node).parent?;
        if crate::scoped::names(s, decl).is_empty() {
            self.coverage.unreleased_maps.insert(call);
        }
        self.coverage.checked(call);
        Some(Local::PlainMap)
    }
    // A mutable accumulator and a distinct, borrowed table. Only worker
    // heads and read-only sibling rows can supply these grants.
    pub(super) fn merge_maps(&mut self, at: Ref, depth: usize) -> Option<bool> {
        use private::Access::*;
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let [ptr, src] = s.group(at.node, "args") else {
            return None;
        };
        if s.node(*ptr).kind != "Unary"
            || s.node(*ptr).op != "&"
            || !self.local(r(*src), Local::MapInput)
            || !self.local(r(s.role(*ptr, "expr")?), Local::JoinedHead)
        {
            return None;
        }
        let target = self.called_body(at, depth + 1)?;
        Some(self.isolated_call(target, &[Map, ReadMap], depth + 1))
    }
    fn tail(&self, at: Ref) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        (s.node(at.node).kind == "Slice"
            && s.text(s.role(at.node, "low")?) == "1"
            && s.role(at.node, "high").is_none()
            && s.role(at.node, "max").is_none())
        .then(|| s.role(at.node, "expr").map(|node| Ref { node, ..at }))
        .flatten()
    }
    pub(super) fn joined_range(&self, at: Ref) -> bool {
        self.tail(at)
            .is_some_and(|r| self.local(r, Local::JoinedTail))
    }
    fn head_transfer(&mut self, at: Ref, rows: Ref) -> Option<()> {
        let s = &self.r.sources[at.file];
        let [name] = s.group(at.node, "names") else {
            return None;
        };
        let [v] = s.group(at.node, "values") else {
            return None;
        };
        if s.node(at.node).kind != "Declaration"
            || s.node(*name).kind != "Ident"
            || s.text(*name) == "_"
            || s.role(at.node, "type").is_some()
            || !plain_local_attributes(s, at.node)
            || !crate::scoped::names(s, at.node).is_empty()
            || s.node(*v).kind != "Index"
            || s.text(s.role(*v, "index")?) != "0"
            || !self.same_array(
                Ref {
                    node: s.role(*v, "expr")?,
                    ..at
                },
                rows,
            )
            || !self.bind(s.text(*name), Local::JoinedHead)
        {
            return None;
        }
        Some(())
    }
    fn same_array(&self, at: Ref, owner: Ref) -> bool {
        self.r.sources[at.file].node(at.node).kind == "Ident"
            && self
                .r
                .symbol(at)
                .is_some_and(|i| self.r.symbol(owner) == Some(i))
    }
    fn deletes(&self, at: Ref, owner: Ref) -> Option<()> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let call = s.role(at.node, "expr")?;
        let [v] = s.group(call, "args") else {
            return None;
        };
        (s.node(at.node).kind == "ExpressionStatement"
            && s.node(call).kind == "Call"
            && self.r.native_builtin(r(s.role(call, "callee")?), "delete")
            && self.same_array(r(*v), owner))
        .then_some(())
    }
    // All maps are either cleaned through their row or the first one is
    // moved out. A transferred header can never be used through the slice.
    fn clean_rows(&self, at: Ref, rows: Ref) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let [item] = s.group(at.node, "names") else {
            return None;
        };
        if s.node(at.node).kind != "Range"
            || s.node(*item).kind != "Ident"
            || !s.node(at.node).op.is_empty()
            || ["init", "value_type", "index_type"]
                .iter()
                .any(|k| s.role(at.node, k).is_some())
        {
            return None;
        }
        let seq = r(s.role(at.node, "expr")?);
        let split = !self.same_array(seq, rows);
        if split && !self.same_array(self.tail(seq)?, rows) {
            return None;
        }
        let body = s.role(at.node, "body")?;
        let [v] = s.node(body).children.as_ref() else {
            return None;
        };
        if s.node(body).kind != "Block" {
            return None;
        }
        self.deletes(r(*v), r(*item))?;
        Some(split)
    }
}

impl Check<'_, '_> {
    // Consume one complete interval, from both fresh allocations through
    // the join. Only the post-join storage classes enter the caller's scope.
    pub(super) fn worker_interval(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        use private::Access::*;
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        if s.node(at.node).kind != "Declaration" {
            return None;
        }
        let fixed = s
            .role(at.node, "type")
            .is_some_and(|t| s.node(t).kind == "ArrayType" && s.role(t, "len").is_some());
        if !fixed
            && !matches!(s.group(at.node,"values"),[v] if s.node(*v).kind=="Call" &&
            s.role(*v,"callee").is_some_and(|c|self.r.native_builtin(r(c),"make")))
        {
            return None;
        }
        let block = s.node(at.node).parent?;
        let seq = s.node(block).children.as_ref();
        let pos = seq
            .binary_search_by_key(&s.node(at.node).span.start, |v| s.node(*v).span.start)
            .ok()?;
        let [first, second, a, b, c, rest @ ..] = &seq[pos..] else {
            return None;
        };
        if *first != at.node || s.node(*second).kind != "Declaration" {
            return None;
        }
        // Cleanup may be registered immediately before launching or
        // immediately following a complete join. No intervening exit.
        let (defer, range, join) = if s.node(*a).kind == "Defer" {
            (a, b, c)
        } else if s.node(*c).kind == "Defer" {
            (c, a, b)
        } else {
            return None;
        };
        let group = partitions::dispatch(self.r, r(*range))?;
        let (handles, rows) = self.partition(at, r(*second), &group, depth + 1)?;
        let row = rows.element;
        let maps = self.inline_map(row, depth + 1).is_some();
        if !maps && !self.shapes.plain(row, depth + 1) {
            return None;
        }
        let target = self.known_procedure(group.callback, depth + 1)?;
        // Only direct callback constants may be treated as known
        // independently of the caller's flow-sensitive local bindings.
        if self.r.sources[group.callback.file]
            .node(group.callback.node)
            .kind
            != "Ident"
            || self.shapes.procedure(group.callback, depth + 1).is_none()
        {
            return None;
        }
        let mut params = vec![Value; s.group(group.launch.node, "args").len() - 1];
        params[0] = if maps { Map } else { Pointer };
        if !self.isolated_call(target, &params, depth + 1) {
            return None;
        }
        if !partitions::failure_path(self.r, &group) {
            self.note(r(*range),"A failed thread launch must leave the row private or run the same callback on that row.");
            return None;
        }
        if partitions::guarded_sweep(self.r, r(*join), group.handles, "join").is_none() {
            self.note(r(*join),"Before accessing any results, join every successfully created thread and skip nil handles.");
            return None;
        }
        let cleanup = s.role(*defer, "stmt")?;
        if s.node(cleanup).kind != "Block" {
            return None;
        }
        let [destroy, releases @ ..] = s.node(cleanup).children.as_ref() else {
            return None;
        };
        partitions::guarded_sweep(self.r, r(*destroy), group.handles, "destroy")?;
        // Row cleanup must precede releasing its backing storage. Each
        // heap allocation needs one delete. Stack arrays have no such duty.
        let (middle, outer) = releases.split_at_checked(usize::from(maps))?;
        match (handles.heap, rows.heap, outer) {
            (false, false, []) => {}
            (true, false, [h]) => self.deletes(r(*h), group.handles)?,
            (false, true, [v]) => self.deletes(r(*v), group.rows)?,
            (true, true, [a, b]) if self.deletes(r(*a), group.handles).is_some() => {
                self.deletes(r(*b), group.rows)?
            }
            (true, true, [a, b]) => {
                self.deletes(r(*a), group.rows)?;
                self.deletes(r(*b), group.handles)?;
            }
            _ => return None,
        }
        let mut last = r(*c);
        let kind = match (maps, middle) {
            (false, []) => {
                if rows.heap {
                    Local::SliceOwner
                } else {
                    Local::Scalar
                }
            }
            (true, [each]) => {
                if self.clean_rows(r(*each), group.rows)? {
                    for &node in rest {
                        if !self.step(r(node), depth + 1) {
                            return None;
                        }
                        if s.node(node).kind != "Other" || !comment_group(s, node) {
                            last = r(node);
                            break;
                        }
                    }
                    self.head_transfer(last, group.rows)?;
                    Local::JoinedTail
                } else {
                    Local::MapRows(row, true)
                }
            }
            _ => return None,
        };
        let mark_deferred = rows.heap || maps;
        let rows = s.text(group.rows.node);
        if !self.bind(s.text(group.handles.node), Local::RetiredHandles) || !self.bind(rows, kind) {
            return None;
        }
        if mark_deferred {
            self.deferred.insert(rows.into());
        }
        self.uses_runtime = true;
        self.coverage.checked(group.launch);
        Some(last)
    }
}
