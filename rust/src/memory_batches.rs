//! A pool can hand out disjoint rows of a fresh fixed-length slice. While
//! earlier rows may be in use, the loop can only initialize the current row
//! and enqueue it once. No caller statement may intervene before the join.
use super::*;

#[derive(Clone, Copy, PartialEq)]
enum Stage {
    Init,
    DestroyOnExit,
    Start,
    Dispatch,
    Join,
}

pub(super) struct Pool {
    binding: Ref,
    stage: Stage,
}

impl Check<'_, '_> {
    pub(super) fn batch_record(&self, base: Ref) -> Option<Ref> {
        let s = &self.r.sources[base.file];
        if s.node(base.node).kind != "Ident" {
            return None;
        }
        let Local::Batch(ty) = self.locals.get(s.text(base.node))? else {
            return None;
        };
        Some(*ty)
    }
    pub(super) fn batch_storage(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        if s.node(at.node).kind != "Call"
            || !self.r.native_builtin(r(s.role(at.node, "callee")?), "make")
        {
            return None;
        }
        let [array, count] = s.group(at.node, "args") else {
            return None;
        };
        if s.node(*array).kind != "ArrayType"
            || !s.node(*array).op.is_empty()
            || s.role(*array, "len").is_some()
        {
            return None;
        }
        let ty = self.record_definition(r(s.role(*array, "elem")?), depth + 1)?;
        let kind = if self.r.sources[ty.file].node(ty.node).kind == "MapType" {
            Local::MapRows(self.inline_map(ty, depth + 1)?, false)
        } else {
            let fields = self.row_fields(ty, depth + 1)?;
            if fields.is_empty() || fields.contains(&true) {
                return None;
            }
            Local::Batch(ty)
        };
        if !self.required_expr(r(*count), depth + 1) {
            return None;
        }
        self.uses_runtime = true;
        Some(kind)
    }
    // Recover the actual payload type only for this worker invocation. The
    // task ABI's raw data pointer confers no general cast permission.
    pub(super) fn task_borrow(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        if s.node(at.node).kind != "Call" {
            return None;
        }
        let c = s.role(at.node, "callee")?;
        if s.node(c).kind != "Paren" {
            return None;
        }
        let ptr = s.role(c, "expr")?;
        let [arg] = s.group(at.node, "args") else {
            return None;
        };
        if s.node(ptr).kind != "PointerType"
            || s.node(*arg).kind != "Selector"
            || s.node(*arg).op != "."
            || s.text(s.role(*arg, "field")?) != "data"
        {
            return None;
        }
        let base = s.role(*arg, "expr")?;
        if s.node(base).kind != "Ident" {
            return None;
        }
        let Local::TaskData(record) = *self.locals.get(s.text(base))? else {
            return None;
        };
        if self.record_definition(r(s.role(ptr, "elem")?), depth + 1)? != record {
            return None;
        }
        Some(
            if self.r.sources[record.file].node(record.node).kind == "MapType" {
                Local::MapWorker
            } else {
                Local::Borrow
            },
        )
    }

    fn prepare_row(&mut self, at: Ref, row: Ref, index: Option<Ref>, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let n = s.node(at.node);
        let part = |k| s.role(at.node, k).map(r);
        let next = |this: &mut Self, x| this.prepare_row(x, row, index, depth + 1);
        match n.kind.as_str() {
            "Assignment" => {
                let ([left], [right]) = (s.group(at.node, "lhs"), s.group(at.node, "rhs")) else {
                    return false;
                };
                s.node(*left).kind == "Selector"
                    && s.node(*left).op == "."
                    && s.role(*left, "expr").is_some_and(|id| {
                        s.node(id).kind == "Ident"
                            && self
                                .r
                                .symbol(r(id))
                                .is_some_and(|v| Some(v) == self.r.symbol(row))
                    })
                    && next(self, r(*right))
            }
            "If" => {
                s.role(at.node, "init").is_none()
                    && s.role(at.node, "else").is_none()
                    && n.children.len() == 2
                    && ["cond", "body"]
                        .iter()
                        .all(|k| part(k).is_some_and(|v| next(self, v)))
            }
            "Block" => n.children.iter().all(|&id| next(self, r(id))),
            "Ident" => {
                self.local(at, Local::Scalar)
                    || index.is_some_and(|i| {
                        self.r
                            .symbol(at)
                            .is_some_and(|a| Some(a) == self.r.symbol(i))
                    })
            }
            "Literal" => matches!(n.op.as_str(), "integer" | "float"),
            "Binary" => ["left", "right"]
                .iter()
                .all(|k| part(k).is_some_and(|v| next(self, v))),
            "Paren" => part("expr").is_some_and(|v| next(self, v)),
            _ => false,
        }
    }
    fn pool_args<'s>(&'s self, at: Ref, pool: Ref, member: &str) -> Option<&'s [NodeId]> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        if s.node(at.node).kind != "ExpressionStatement" {
            return None;
        }
        let call = s.role(at.node, "expr")?;
        if s.node(call).kind != "Call"
            || s.node(call).spans.contains_key("ellipsis")
            || self
                .r
                .library_member(r(s.role(call, "callee")?), "core:thread")
                .as_deref()
                != Some(member)
        {
            return None;
        }
        let [ptr, args @ ..] = s.group(call, "args") else {
            return None;
        };
        let id = s.role(*ptr, "expr")?;
        (s.node(*ptr).kind == "Unary"
            && s.node(*ptr).op == "&"
            && s.node(id).kind == "Ident"
            && self.r.symbol(r(id))? == self.r.symbol(pool)?)
        .then_some(args)
    }
    fn dispatch_rows(&mut self, at: Ref, pool: Ref, depth: usize) -> Option<()> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        if s.node(at.node).kind != "Range"
            || !s.node(at.node).op.is_empty()
            || ["init", "value_type", "index_type"]
                .iter()
                .any(|k| s.role(at.node, k).is_some())
        {
            return None;
        }
        let input = r(s.role(at.node, "expr")?);
        let maps = self.map_rows(input);
        let record = self
            .batch_record(input)
            .or_else(|| maps.map(|(ty, _)| ty))?;
        let [address, tail @ ..] = s.group(at.node, "names") else {
            return None;
        };
        if s.node(*address).kind != "Unary" || s.node(*address).op != "&" || tail.len() > 1 {
            return None;
        }
        let row = r(s.role(*address, "expr")?);
        if s.node(row.node).kind != "Ident" {
            return None;
        }
        let index = tail.first().copied().map(r);
        let body = s.role(at.node, "body")?;
        if s.node(body).kind != "Block" {
            return None;
        }
        let (send, setup) = s.node(body).children.split_last()?;
        if maps.is_some()
            && (!setup.is_empty() || self.locals.values().any(|v| *v == Local::MapInput))
        {
            return None;
        }
        let [allocator, callback, payload] = *self.pool_args(r(*send), pool, "pool_add_task")?
        else {
            return None;
        };
        let id = s.role(payload, "expr")?;
        if !self.context_allocator(r(allocator))
            || s.node(payload).kind != "Unary"
            || s.node(payload).op != "&"
            || s.node(id).kind != "Ident"
            || self.r.symbol(r(id))? != self.r.symbol(row)?
            || s.node(callback).kind != "Ident"
            || index.is_some_and(|i| {
                s.node(i.node).kind != "Ident" || self.locals.contains_key(s.text(i.node))
            })
            || self.locals.contains_key(s.text(row.node))
            || !setup
                .iter()
                .all(|&node| self.prepare_row(r(node), row, index, depth + 1))
        {
            return None;
        }
        let target = self.known_procedure(r(callback), depth + 1)?;
        self.worker_body(target, r(*send), Some(record), depth + 1)
            .then_some(())
    }
    pub(super) fn pool_stmt(
        &mut self,
        at: Ref,
        state: &mut Option<Pool>,
        depth: usize,
    ) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let n = s.node(at.node);
        let Some(pool) = state else {
            if n.kind != "Declaration"
                || self
                    .r
                    .library_member(r(s.role(at.node, "type")?), "core:thread")
                    .as_deref()
                    != Some("Pool")
            {
                return None;
            }
            let [name] = s.group(at.node, "names") else {
                return Some(false);
            };
            if !n.mutable
                || !s.group(at.node, "attributes").is_empty()
                || !s.group(at.node, "values").is_empty()
                || !crate::scoped::names(s, at.node).is_empty()
                || !self.step(at, depth)
                || !self.bind(s.text(*name), Local::Pool)
            {
                return Some(false);
            }
            *state = Some(Pool {
                binding: r(*name),
                stage: Stage::Init,
            });
            return Some(true);
        };
        if n.kind == "Other" && comment_group(s, at.node) {
            return Some(true);
        }
        if !self.step(at, depth) {
            return Some(false);
        }
        let p = pool.binding;
        let empty = |this: &Self, name| this.pool_args(at, p, name) == Some(&[][..]);
        pool.stage = match pool.stage {
            Stage::Init if matches!(self.pool_args(at,p,"pool_init"),Some(&[a,count]) if self.context_allocator(r(a)) && self.local(r(count),Local::Scalar)) => {
                Stage::DestroyOnExit
            }
            Stage::DestroyOnExit
                if n.kind == "Defer"
                    && s.role(at.node, "stmt").is_some_and(|v| {
                        self.pool_args(r(v), p, "pool_destroy") == Some(&[][..])
                    }) =>
            {
                Stage::Start
            }
            Stage::Start if empty(self, "pool_start") => Stage::Dispatch,
            Stage::Dispatch if n.kind == "Declaration" => return Some(self.stmt(at, depth + 1)),
            Stage::Dispatch if self.dispatch_rows(at, p, depth + 1).is_some() => Stage::Join,
            Stage::Join if empty(self, "pool_finish") => {
                *state = None;
                return Some(true);
            }
            _ => {
                self.note(at,"The pool must enqueue one exclusive row per task, finish before caller access, and destroy the pool on exit.");
                return Some(false);
            }
        };
        Some(true)
    }
}
