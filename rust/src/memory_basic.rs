//! Source-bound, synchronous basic operations over live flat inputs. A
//! container that owns only its header must retain its input's restrictions.
use super::*;

impl Check<'_, '_> {
    pub(super) fn context_allocator(&self, at: Ref) -> bool {
        let s=&self.r.sources[at.file];
        s.node(at.node).kind=="Selector" && s.role(at.node,"expr").is_some_and(|id|
            s.node(id).kind=="Implicit" && s.text(id)=="context")
            && s.role(at.node,"field").is_some_and(|id|s.text(id)=="allocator")
    }

    pub(super) fn text_map_slot(&mut self, at:Ref,depth:usize)->bool {
        let s=&self.r.sources[at.file];
        s.node(at.node).kind=="Index"
            && s.role(at.node,"expr").is_some_and(|node|self.local(Ref{node,..at},Local::TextKeyMap))
            && s.role(at.node,"index").is_some_and(|node|self.shapes.constant_text(Ref{node,..at},depth+1))
    }

    // A saved allocator is only a snapshot. Prove the restore at the same
    // lexical depth, before admitting a region with no allocator available.
    // The ordinary checker still validates each observation and release.
    fn null_allocator_region(&mut self, at: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let mut stmts = s
            .node(at.node)
            .children
            .iter()
            .copied()
            .filter(|&id| !comment_group(s, id));
        let save = stmts.next()?;
        if s.node(save).kind != "Declaration"
            || s.role(save, "type").is_some()
            || !s.group(save, "attributes").is_empty()
            || !crate::scoped::names(s, save).is_empty()
        {
            return None;
        }
        let ([name], [init]) = (s.group(save, "names"), s.group(save, "values")) else {
            return None;
        };
        if !self.context_allocator(r(*init)) {
            return None;
        }
        let set = stmts.next()?;
        let restore = stmts.next()?;
        let assignment = |id| {
            if s.node(id).kind != "Assignment" || s.node(id).op != "=" {
                return None;
            }
            let ([dst], [src]) = (s.group(id, "lhs"), s.group(id, "rhs")) else {
                return None;
            };
            self.context_allocator(r(*dst)).then_some(*src)
        };
        let call = assignment(set)?;
        if s.node(call).kind != "Call"
            || !s.group(call, "args").is_empty()
            || self
                .r
                .library_member(r(s.role(call, "callee")?), "core:mem")
                .as_deref()
                != Some("nil_allocator")
            || s.node(restore).kind != "Defer"
        {
            return None;
        }
        let saved = assignment(s.role(restore, "stmt")?)?;
        if s.node(saved).kind != "Ident" || s.text(saved) != s.text(*name) {
            return None;
        }
        let mark = self.declared.len();
        let ok = self.stmt(r(save), depth + 1)
            && self.local(r(saved), Local::AllocatorSnapshot)
            && self.step(r(set), depth + 1)
            && self.step(r(restore), depth + 1)
            && stmts.all(|id| {
                let allowed = match s.node(id).kind.as_str() {
                    "Declaration" => {
                        s.group(id, "values").is_empty()
                            && s.group(id, "attributes").is_empty()
                            && crate::scoped::names(s, id).is_empty()
                            && s.role(id, "type").is_some_and(|ty| {
                                self.r.logical_type(r(ty)).is_some()
                                    || values::number(self.r, r(ty))
                            })
                    }
                    "ExpressionStatement" => s.role(id, "expr").is_some_and(|expr| {
                        let Some(c) = s.role(expr, "callee") else {
                            return false;
                        };
                        let [arg] = s.group(expr, "args") else {
                            return false;
                        };
                        if self.r.native_builtin(r(c), "delete") {
                            return self.local(r(*arg), Local::Big)
                                && self.declared[mark..].iter().any(|v| v == s.text(*arg));
                        }
                        self.r.native_builtin(r(c), "assert")
                            && self.allocator_free_predicate(r(*arg), depth + 1)
                    }),
                    _ => false,
                };
                allowed && self.stmt(r(id), depth + 1)
            });
        self.restore(mark);
        if ok {
            self.coverage.checked(r(call));
        }
        Some(ok)
    }

    fn allocator_free_predicate(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let part = |k| s.role(at.node, k).map(|node| Ref { node, ..at });
        match n.kind.as_str() {
            "Binary" if matches!(n.op.as_str(), "&&" | "||") => {
                part("left").is_some_and(|a| self.allocator_free_predicate(a, depth + 1))
                    && part("right").is_some_and(|b| self.allocator_free_predicate(b, depth + 1))
            }
            "Unary" if n.op == "!" => {
                part("expr").is_some_and(|a| self.allocator_free_predicate(a, depth + 1))
            }
            "Paren" => part("expr").is_some_and(|a| self.allocator_free_predicate(a, depth + 1)),
            "Call" => {
                s.group(at.node, "args")
                    .iter()
                    .all(|&id| s.node(id).kind == "Ident")
                    && part("callee").is_some_and(|c| {
                        matches!(
                            crate::evaluation::library_member(self.r, c, "thor:big").as_deref(),
                            Some("equal" | "is_zero")
                        )
                    })
            }
            "Ident" => self.local(at, Local::Scalar),
            _ => false,
        }
    }

    // Limit an allocator substitution to a closed lexical block of local
    // buffers and observers. In particular no writes to an outer binding,
    // deferred calls, nested procedures, or escaping borrows.
    pub(super) fn scoped_allocator_block(&mut self, at: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let (&first, rest) = s.node(at.node).children.split_first()?;
        if s.node(first).kind == "Declaration" || comment_group(s,first) {
            return self.null_allocator_region(at,depth);
        }
        if s.node(first).kind != "Assignment" || s.node(first).op != "=" {
            return None;
        }
        let ([dst], [call]) = (s.group(first, "lhs"), s.group(first, "rhs")) else {
            return None;
        };
        if s.node(*dst).kind != "Selector"
            || s.node(s.role(*dst, "expr")?).kind != "Implicit"
            || s.text(s.role(*dst, "expr")?) != "context"
            || s.text(s.role(*dst, "field")?) != "allocator"
            || s.node(*call).kind != "Call"
            || !s.group(*call, "args").is_empty()
            || crate::evaluation::library_member(self.r, r(s.role(*call, "callee")?), "thor:basic")
                .as_deref()
                != Some("scoped_arena")
        {
            return None;
        }
        let mark = self.declared.len();
        let ok = rest.iter().all(|&stmt| {
            let next = r(stmt);
            if !self.step(next, depth) {
                return false;
            }
            if s.node(stmt).kind=="Block" {
                return self.scoped_allocator_block(next,depth+1)==Some(true);
            }
            // Even a scalar argument could hide a helper which allocates
            // through the temporary context and stores into an outer owner.
            if !s.descendants(stmt).all(|node| {
                if s.node(node).kind != "Call" {
                    return true;
                }
                self.step(r(node), depth + 1)
                    && s.role(node, "callee").is_some_and(|c| {
                        startup::output(self.r, r(c)).is_some()
                            || matches!(crate::evaluation::library_member(self.r,r(c),"thor:basic").as_deref(),Some("range"|"to_set"))
                            || ["make", "len", "panic"]
                                .iter()
                                .any(|name| self.r.native_builtin(r(c), name))
                    })
            }) {
                return false;
            }
            let allowed = match s.node(stmt).kind.as_str() {
                "Declaration" => {
                    let [v] = s.group(stmt, "values") else {
                        return false;
                    };
                    (s.node(*v).kind == "Interpolation"
                        || self.flat_storage(r(*v), depth + 1) == Some(Local::SliceOwner)
                        || matches!(self.basic_result(r(*v),depth+1),Some(Local::SliceOwner|Local::PlainSet)))
                        && s.role(stmt, "type").is_none()
                        && s.group(stmt, "attributes").is_empty()
                        && crate::scoped::names(s, stmt).is_empty()
                }
                "If" => {
                    let Some(body) = s.role(stmt, "body") else {
                        return false;
                    };
                    let [stop] = s.node(body).children.as_ref() else {
                        return false;
                    };
                    s.node(body).kind == "Block"
                        && s.role(stmt, "init").is_none()
                        && s.role(stmt, "else").is_none()
                        && s.node(*stop).kind == "ExpressionStatement"
                        && s.role(*stop, "expr")
                            .and_then(|x| s.role(x, "callee"))
                            .is_some_and(|c| self.r.native_builtin(r(c), "panic"))
                }
                "ExpressionStatement" => s
                    .role(stmt, "expr")
                    .and_then(|x| s.role(x, "callee"))
                    .is_some_and(|c| startup::output(self.r, r(c)).is_some()),
                _ => return comment_group(s, stmt),
            };
            allowed && self.stmt(next, depth + 1)
        });
        self.restore(mark);
        if ok {
            self.uses_runtime = true;
            self.coverage.checked(r(*call));
        }
        Some(ok)
    }

    // Public default-allocator text producers. A named option can have
    // effects too, so use the same read-only rules as elidable operands.
    pub(super) fn format_string(&mut self, site: Ref, depth: usize) -> bool {
        let s = &self.r.sources[site.file];
        let child = |node| Ref {node, ..site};
        let Some(callee) = s.role(site.node,"callee") else {return false};
        let [value, options @ ..] = s.group(site.node, "args") else {return false};
        if s.node(site.node).spans.contains_key("ellipsis") {return false}
        match crate::evaluation::library_member(self.r, child(callee), "thor:format").as_deref() {
            Some("group_integer") if options.is_empty() => {},
            Some("format") if options.iter().all(|&arg| s.node(arg).kind=="FieldValue"
                && s.role(arg,"field").is_some_and(|k|matches!(s.text(k), "width"|"align"|"fill"|"grouping"))
                && s.role(arg,"value").is_some_and(|v|self.assertion_operand(child(v),depth+1))) => {},
            _ => return false,
        }
        self.assertion_operand(child(*value),depth+1) || self.text_value(child(*value),depth+1)
            || self.local(child(*value),Local::Big)
    }

    fn format_input(&mut self, at: Ref, depth: usize) -> bool {
        self.shapes.literal(at, depth)
            || self.local(at, Local::Scalar)
            || self.local(at, Local::Big)
            || self.live_flat_slice(at, depth)
            || self.text_value(at, depth)
    }
    pub(super) fn basic_pair(
        &mut self,
        at: Ref,
        owner: NodeId,
        status: NodeId,
        depth: usize,
    ) -> Option<bool> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Call" {
            return None;
        }
        let [arg] = s.group(at.node, "args") else {
            return None;
        };
        let arg = Ref { node: *arg, ..at };
        let name = crate::evaluation::library_member(
            self.r,
            Ref {
                node: s.role(at.node, "callee")?,
                ..at
            },
            "thor:basic",
        )?;
        let (out, err) = match name.as_str() {
            "_string" if self.format_input(arg, depth + 1) => (Local::OwnedText, Local::ReadError),
            "try_hash"
                if self.local(arg, Local::TextKeyMap) || self.closed_read(arg, depth+1) || self.format_input(arg, depth + 1) =>
            {
                (Local::Scalar, Local::Scalar)
            }
            name if crate::memory_contracts::basic_parser(name)
                && self.text_value(arg, depth + 1) =>
            {
                (Local::Scalar, Local::Scalar)
            }
            _ => return None,
        };
        self.uses_runtime = true;
        self.coverage.checked(at);
        Some(
            self.step(at, depth)
                && (s.text(owner) == "_" || self.bind(s.text(owner), out))
                && (s.text(status) == "_" || self.bind(s.text(status), err)),
        )
    }

    pub(super) fn basic_result(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let call = if s.node(at.node).kind == "OrPanic" {
            s.role(at.node, "expr")?
        } else {
            at.node
        };
        if s.node(call).kind != "Call" {
            return None;
        }
        let callee = r(s.role(call, "callee")?);
        let spelling = s.text(callee.node).rsplit('.').next()?;
        if !matches!(
            spelling,
            "_string"
                | "to_set"
                | "to_slice"
                | "sorted"
                | "fmap"
                | "filter"
                | "split"
                | "join"
                | "table"
                | "clone"
                | "range"
        ) || crate::evaluation::library_member(self.r, callee, "thor:basic").as_deref()
            != Some(spelling)
            || !self.step(at, depth)
        {
            return None;
        }
        let args = s.group(call, "args");
        let a = r(*args.first()?);
        let kind = match (spelling, args) {
            ("_string", [_]) if self.format_input(a, depth + 1) => Local::OwnedText,
            ("to_set", [_]) if self.live_flat_slice(a, depth + 1)
                || self.fixed_literal(a) && self.assertion_operand(a, depth+1) => Local::PlainSet,
            ("to_slice", [_]) if self.local(a, Local::PlainSet) || self.numeric_set(a) => Local::SliceOwner,
            ("sorted", [_, cmp]) => {
                let cmp = if s.node(*cmp).kind == "FieldValue" {
                    if s.text(s.role(*cmp, "field")?) != "less" {
                        return None;
                    }
                    r(s.role(*cmp, "value")?)
                } else {
                    r(*cmp)
                };
                let row = match self.row_kind(a) {
                    Some(Local::LiteralRows(t) | Local::OwnedRows(t)) => Some(t),
                    _ if self.live_flat_slice(a, depth + 1) => None,
                    _ => return None,
                };
                if !self.comparator(cmp, row, depth + 1) {
                    return None;
                }
                row.map_or(Local::SliceOwner, Local::OwnedRows)
            }
            ("fmap" | "filter", [_, callback])
                if self.live_flat_slice(a, depth + 1)
                    && self.callback_body(r(*callback), false, depth + 1) =>
            {
                Local::SliceOwner
            }
            ("split", [_] | [_, _])
                if args
                    .iter()
                    .all(|&v| self.shapes.constant_text(r(v), depth + 1)) =>
            {
                Local::TextParts
            }
            ("join", [_] | [_, _])
                if self.local(a, Local::TextParts)
                    && args[1..].iter().all(|&v| self.text_value(r(v), depth + 1)) =>
            {
                Local::OwnedText
            }
            ("table", [_])
                if self.row_literal(a, depth + 1).is_some() || self.row_kind(a).is_some() =>
            {
                Local::OwnedText
            }
            // clone copies a slice header. Only borrow storage whose lifetime
            // cannot be ended by an explicit delete or a relocation.
            ("clone", [_])
                if self.local(a, Local::Table) || self.local(a, Local::LiteralColumn) =>
            {
                Local::Table
            }
            ("range", [_] | [_, _] | [_, _, _])
                if args.iter().all(|&v| self.shapes.literal(r(v), depth + 1)) =>
            {
                Local::SliceOwner
            }
            _ => return None,
        };
        self.uses_runtime = true;
        self.coverage.checked(r(call));
        Some(kind)
    }

    pub(super) fn basic_scalar(
        &mut self,
        at: Ref,
        callee: Ref,
        depth: usize,
        elidable: bool,
    ) -> bool {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let args = s.group(at.node, "args");
        let name = s.text(callee.node).rsplit('.').next().unwrap_or_default();
        if name == "#hash"
            && s.node(callee.node).kind == "Directive"
            && matches!(args, [_, _])
            && args
                .iter()
                .all(|&v| s.node(v).kind == "Literal" && s.node(v).op == "string")
        {
            self.coverage.checked(at);
            return true;
        }
        if !matches!(name, "ord" | "chr" | "size" | "sum" | "random" | "hash")
            || crate::evaluation::library_member(self.r, callee, "thor:basic").as_deref()
                != Some(name)
            || !self.step(at, depth)
        {
            return false;
        }
        // An elidable assertion may only observe values. Do not send
        // an index, bound or nested call to the ordinary expression checker.
        if elidable && name=="sum" && matches!(args,[v] if s.node(*v).kind=="Slice"
            && s.role(*v,"expr").is_some_and(|id| self.readable_sequence(r(id)))
            && ["low","high","max"].iter().all(|k|s.role(*v,k).is_none_or(|id|self.assertion_operand(r(id),depth+1)))) {
            self.coverage.checked(at);
            self.uses_runtime=true;
            return true;
        }
        if elidable
            && args.iter().any(|&n| {
                !matches!(s.node(n).kind.as_str(), "Ident" | "Literal" | "Compound")
                    || s.node(n).kind == "Compound" && !self.shapes.table(r(n), depth + 1)
            })
        {
            return false;
        }
        let ok = match (name, args) {
            ("chr", [v]) => {
                self.shapes.literal(r(*v), depth + 1) || self.local(r(*v), Local::Scalar)
            }
            ("ord" | "size" | "sum", [v]) => self.format_input(r(*v), depth + 1),
            ("random", [t, bounds @ ..]) if !elidable && bounds.len() <= 2 => {
                values::number(self.r, r(*t))
                    && bounds.iter().all(|&n| self.shapes.literal(r(n), depth + 1))
            }
            ("hash", [v, opts @ ..]) => {
                (self.format_input(r(*v), depth + 1)
                    || self.local(r(*v), Local::Array)
                    || self.local(r(*v), Local::ArrayOwner))
                    && opts.iter().all(|&x| {
                        s.node(x).kind == "FieldValue"
                            && s.role(x, "field").is_some_and(|k| s.text(k) == "algorithm")
                            && s.role(x, "value")
                                .is_some_and(|w| s.node(w).kind == "ImplicitSelector")
                    })
            }
            _ => false,
        };
        if ok {
            self.coverage.checked(at);
            self.uses_runtime = true;
        }
        ok
    }

    pub(super) fn basic_comparison(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let (Some(l), Some(h)) = (s.role(at.node, "left"), s.role(at.node, "right")) else {
            return false;
        };
        if s.node(at.node).op == "in" && self.local(r(h), Local::PlainSet) {
            return self.assertion_operand(r(l), depth + 1);
        }
        if !matches!(s.node(at.node).op.as_str(), "==" | "!=") {
            return false;
        }
        let unary = |n| {
            let [v] = s.group(n, "args") else { return None };
            (s.node(n).kind == "Call").then_some((r(s.role(n, "callee")?), r(*v)))
        };
        let Some((c, v)) = unary(l) else { return false };
        if self.r.native_builtin(c, "raw_data") {
            return self.readable_sequence(v)
                && unary(h).is_some_and(|(f, x)| {
                    self.r.native_builtin(f, "raw_data") && self.readable_sequence(x)
                });
        }
        if !self.readable_sequence(v) {
            return false;
        }
        match crate::evaluation::library_member(self.r, c, "thor:basic").as_deref() {
            Some("type") => self.flat_slice_type(r(h), depth + 1),
            Some("size") => unary(h).is_some_and(|(f, x)| {
                self.r.native_builtin(f, "size_of") && self.flat_slice_type(x, depth + 1)
            }),
            _ => false,
        }
    }
}
