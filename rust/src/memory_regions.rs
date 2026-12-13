//! Separate an array's relocatable buffer from the lifetime of the elements it
//! points into. A queue contains only addresses of inline, fixed local storage
//! that lives at least until the queue's enclosing block exits.
use super::*;

impl Check<'_, '_> {
    pub(super) fn declaration_block(&self, name: Ref) -> Option<Ref> {
        let decl = self.r.symbols[self.r.symbol(name)?].reference;
        let src = &self.r.sources[decl.file];
        let block = src.node(decl.node).parent?;
        (src.node(block).kind == "Block").then_some(Ref {
            node: block,
            ..decl
        })
    }

    // Column buffers stay in fixed local storage throughout the zip's scope.
    // The rows themselves are plain values. Never expose a zipped header as
    // a scalar or a pointer. The native view uses the shortest input length.
    pub(super) fn inline_zip(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Call" {
            return false;
        }
        let Some(node) = s.role(at.node, "callee") else {
            return false;
        };
        let callee = Ref { node, ..at };
        if !matches!(s.text(node).rsplit('.').next(), Some("zip" | "soa_zip"))
            || !(self.r.native_builtin(callee, "soa_zip")
                || crate::evaluation::library_member(self.r, callee, "thor:basic").as_deref()
                    == Some("zip"))
        {
            return false;
        }
        let args = s.group(at.node, "args");
        !args.is_empty()
            && args.iter().all(|&arg| {
                if !self.step(Ref { node: arg, ..at }, depth + 1)
                    || s.node(arg).kind != "FieldValue"
                {
                    return false;
                }
                s.role(arg, "value").is_some_and(|v| {
                    let actual = Ref { node: v, ..at };
                    self.local(actual, Local::LiteralColumn)
                        || self.local(actual, Local::LiteralTexts)
                            && self.r.symbol(actual).is_some_and(|i| self.r.symbols[i].immutable)
                        || s.node(v).kind == "Slice"
                            && ["low", "high"].iter().all(|k| s.role(v, k).is_none())
                            && s.role(v, "expr")
                                .is_some_and(|n| self.local(Ref { node: n, ..at }, Local::Array))
                })
            })
    }

    fn arena_operand(&self, call: Ref, member: &str, kind: Local) -> Option<Ref> {
        let s = &self.r.sources[call.file];
        let child = |node| Ref { node, ..call };
        let [arg] = s.group(call.node, "args") else {
            return None;
        };
        let arena = child(s.role(*arg, "expr")?);
        (s.node(call.node).kind == "Call"
            && s.node(*arg).kind == "Unary"
            && s.node(*arg).op == "&"
            && self.local(arena, kind)
            && self
                .r
                .library_member(child(s.role(call.node, "callee")?), "core:mem/virtual")
                .as_deref()
                == Some(member))
        .then_some(arena)
    }

    pub(super) fn arena_transition(&mut self, stmt: Ref) -> bool {
        let s = &self.r.sources[stmt.file];
        let child = |node| Ref { node, ..stmt };
        let initialized = || {
            let expr = s.role(stmt.node, "expr")?;
            if s.node(expr).kind != "OrElse" {
                return None;
            }
            let fail = s.role(expr, "y")?;
            if s.node(fail).kind != "Call"
                || !self
                    .r
                    .native_builtin(child(s.role(fail, "callee")?), "panic")
                || !matches!(s.group(fail,"args"),[msg] if s.node(*msg).op == "string")
            {
                return None;
            }
            self.arena_operand(
                child(s.role(expr, "x")?),
                "arena_init_growing",
                Local::EmptyArena,
            )
        };
        let deferred = || {
            let action = s.role(stmt.node, "stmt")?;
            if s.node(action).kind != "ExpressionStatement" {
                return None;
            }
            self.arena_operand(
                child(s.role(action, "expr")?),
                "arena_destroy",
                Local::LiveArena,
            )
        };
        let (arena, next) = match s.node(stmt.node).kind.as_str() {
            "ExpressionStatement" => (initialized(), Local::LiveArena),
            "Defer" => (deferred(), Local::ScopedArena),
            _ => return false,
        };
        let Some(arena) = arena else {
            return false;
        };
        if self
            .declaration_block(arena)
            .is_none_or(|block| Some(block.node) != s.node(stmt.node).parent)
        {
            return false;
        }
        self.locals.insert(s.text(arena.node).to_owned(), next);
        true
    }

    pub(super) fn arena_slice(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let [ty, len, allocator] = s.group(at.node, "args") else {
            return false;
        };
        let child = |node| Ref { node, ..at };
        let allocator = if s.node(*allocator).kind == "FieldValue" {
            if s.role(*allocator, "field")
                .is_none_or(|n| s.text(n) != "allocator")
            {
                return false;
            }
            let Some(n) = s.role(*allocator, "value") else {
                return false;
            };
            n
        } else {
            *allocator
        };
        s.node(at.node).kind == "Call"
            && s.role(at.node, "callee")
                .is_some_and(|n| self.r.native_builtin(child(n), "make"))
            && self.flat_slice_type(child(*ty), depth + 1)
            && self.expr(child(*len), depth + 1)
            && self
                .arena_operand(child(allocator), "arena_allocator", Local::ScopedArena)
                .is_some()
    }

    pub(super) fn pointer_queue_type(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "DynamicArrayType"
            && s.node(at.node).op.is_empty()
            && s.role(at.node, "capacity").is_none()
            && s.role(at.node, "elem").is_some_and(|p| {
                s.node(p).kind == "PointerType"
                    && s.role(p, "elem")
                        .is_some_and(|node| self.shapes.plain(Ref { node, ..at }, depth + 1))
            })
    }

    pub(super) fn element_region(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |node| Ref { node, ..at };
        match n.kind.as_str() {
            "Ident" => match self.locals.get(s.text(at.node)) {
                Some(Local::Element(region)) => Some(*region),
                _ => None,
            },
            "Unary" if n.op == "&" => {
                let index = s.role(at.node, "expr")?;
                let base = child(s.role(index, "expr")?);
                (s.node(index).kind == "Index"
                    && self.local(base, Local::Array)
                    && self.expr(child(s.role(index, "index")?), depth + 1))
                .then(|| self.declaration_block(base))
                .flatten()
            }
            "Index" => {
                let base = child(s.role(at.node, "expr")?);
                (self.local(base, Local::PointerQueue)
                    && self.expr(child(s.role(at.node, "index")?), depth + 1))
                .then(|| self.declaration_block(base))
                .flatten()
            }
            "Call" => {
                let callee = child(s.role(at.node, "callee")?);
                let [ptr] = s.group(at.node, "args") else {
                    return None;
                };
                if !self.r.native_builtin(callee, "pop") || s.node(*ptr).op != "&" {
                    return None;
                }
                let queue = child(s.role(*ptr, "expr")?);
                if !self.local(queue, Local::PointerQueue) || self.array_in_range(queue) {
                    return None;
                }
                // Odin's empty-pop guard is an assertion in its runtime.
                // The SDK proof verifies its identity and enabled assertions.
                self.uses_runtime = true;
                self.declaration_block(queue)
            }
            _ => None,
        }
    }

    pub(super) fn exchange_body(&mut self, callee: Ref, depth: usize) -> bool {
        let target = self
            .shapes
            .procedure(callee, depth + 1)
            .and_then(|decl| self.procedures.get(&decl).copied());
        let Some(target) = target else {
            let basic = crate::evaluation::library_member(self.r, callee, "thor:basic").as_deref()
                == Some("swap");
            self.uses_runtime |= basic;
            return basic;
        };
        let s = &self.r.sources[target.file];
        let Some(sig) = s.role(target.node, "type") else {
            return false;
        };
        let Some(params) = s.role(sig, "params") else {
            return false;
        };
        let Some(body) = s.role(target.node, "body") else {
            return false;
        };
        if has_directive(s.text(target.node), &[])
            || s.role(sig, "results").is_some()
            || s.node(body).kind != "Block"
        {
            return false;
        }
        let mut names = Vec::new();
        for &f in &*s.node(params).children {
            if s.role(f, "default").is_some()
                || !s.group(f, "attributes").is_empty()
                || !s
                    .role(f, "type")
                    .is_some_and(|t| s.node(t).kind == "PointerType")
            {
                return false;
            }
            names.extend_from_slice(s.group(f, "names"));
        }
        let [first, second] = names.as_slice() else {
            return false;
        };
        let [assign] = s.node(body).children.as_ref() else {
            return false;
        };
        let refers = |deref, name| {
            s.node(deref).kind == "Deref"
                && s.role(deref, "expr").is_some_and(|node| {
                    s.node(node).kind == "Ident"
                        && self.r.symbol(Ref { node, ..target }).is_some_and(|id| {
                            self.r.symbols[id].parameter && self.r.symbols[id].name_node == name
                        })
                })
        };
        s.node(*assign).kind == "Assignment"
            && s.node(*assign).op == "="
            && matches!(s.group(*assign,"lhs"),[a,b] if refers(*a,*first) && refers(*b,*second))
            && matches!(s.group(*assign,"rhs"),[b,a] if refers(*b,*second) && refers(*a,*first))
    }

    pub(super) fn queue_operation(
        &mut self,
        at: Ref,
        queue: Ref,
        name: &str,
        args: &[NodeId],
        depth: usize,
    ) -> bool {
        let s = &self.r.sources[at.file];
        if self.array_in_range(queue)
            || !s
                .node(at.node)
                .parent
                .is_some_and(|p| s.node(p).kind == "ExpressionStatement")
        {
            return false;
        }
        match (name, args) {
            ("clear", []) => true,
            ("resize", [len]) => {
                self.shapes
                    .untyped_integer(Ref { node: *len, ..at }, depth + 1)
                    == Some(0)
            }
            ("swap", [ptr]) if s.node(*ptr).kind == "Unary" && s.node(*ptr).op == "&" => {
                let Some(other) = s.role(*ptr, "expr").map(|node| Ref { node, ..at }) else {
                    return false;
                };
                (self.local(queue, Local::PointerQueue) && self.local(other, Local::PointerQueue)
                    || matches!(
                        (self.record_queue(queue), self.record_queue(other)),
                        (Some((_, false)), Some((_, false)))
                    ))
                    && self.r.symbol(queue) != self.r.symbol(other)
                    && !self.array_in_range(other)
                    && self
                        .declaration_block(queue)
                        .is_some_and(|scope| self.declaration_block(other) == Some(scope))
            }
            ("append", [value]) => {
                let Some(region) = self.element_region(Ref { node: *value, ..at }, depth + 1)
                else {
                    return false;
                };
                let Some(dest) = self.declaration_block(queue) else {
                    return false;
                };
                region.file == dest.file
                    && (region == dest || s.ancestors(dest.node).any(|n| n == region.node))
            }
            _ => false,
        }
    }
}
