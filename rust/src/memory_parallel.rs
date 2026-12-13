//! Synchronous mapping and lexical groups of joined workers. A result is
//! available to the caller after join. Workers get independent value copies
//! or exclusive addresses of distinct, fixed local elements.
use super::*;

#[derive(Default)]
pub(super) struct Workers {
    handles: HashMap<Ref, (Ref, i128)>,
    cells: HashSet<(Ref, i128)>,
    pool: Option<super::batches::Pool>,
    consumed_through: Option<Ref>,
}

impl Workers {
    pub(super) fn is_empty(&self) -> bool {
        self.handles.is_empty() && self.pool.is_none() && self.consumed_through.is_none()
    }
}

impl Check<'_, '_> {
    pub(super) fn callback_body(&mut self, callback: Ref, writes_cell: bool, depth: usize) -> bool {
        let Some(proc) = self.known_procedure(callback, depth + 1) else {
            return false;
        };
        let s = &self.r.sources[proc.file];
        let Some(sig) = s.role(proc.node, "type") else {
            return false;
        };
        let Some(params) = s.role(sig, "params") else {
            return false;
        };
        let [field] = s.node(params).children.as_ref() else {
            return false;
        };
        let [name] = s.group(*field, "names") else {
            return false;
        };
        let Some(mut ty) = s.role(*field, "type") else {
            return false;
        };
        if s.role(*field, "default").is_some()
            || !s.group(*field, "attributes").is_empty()
            || s.node(*field).data["variadic"] == true
            || has_directive(s.text(proc.node), &[])
        {
            return false;
        }
        if writes_cell {
            if s.role(sig, "results").is_some() || s.node(ty).kind != "PointerType" {
                return false;
            }
            let Some(elem) = s.role(ty, "elem") else {
                return false;
            };
            ty = elem;
        } else {
            let Some(results) = s.role(sig, "results") else {
                return false;
            };
            let [result] = s.node(results).children.as_ref() else {
                return false;
            };
            if s.group(*result, "names").len() > 1
                || s.role(*result, "default").is_some()
                || !s
                    .role(*result, "type")
                    .is_some_and(|node| self.shapes.plain(Ref { node, ..proc }, depth + 1))
            {
                return false;
            }
            if self.proofs.is_some_and(|p| p.checked_monomorphic(proc)) {
                return self.shapes.plain(Ref { node: ty, ..proc }, depth + 1);
            }
        }
        if !values::number(self.r, Ref { node: ty, ..proc }) {
            return false;
        }
        let Some(body) = s.role(proc.node, "body") else {
            return false;
        };
        if s.node(body).kind != "Block" {
            return false;
        }
        // A scalar proc may use its own parameter and, for a writing task,
        // the one cell granted at spawn. No globals, captures, escapes or
        // hidden calls. Semantic checking has already verified operand types.
        s.descendants(body).all(|node| {
            let at = Ref { node, ..proc };
            self.step(at, depth + 1)
                && match s.node(node).kind.as_str() {
                    "Block" | "Return" | "If" | "Paren" => true,
                    "Ident" => self.r.symbol(at).is_some_and(|id| {
                        self.r.symbols[id].parameter
                            && self.r.symbols[id].name_node == *name
                            && self.r.symbols[id].reference.file == proc.file
                    }),
                    "Literal" => matches!(s.node(node).op.as_str(), "integer" | "float" | "rune"),
                    "Unary" => matches!(s.node(node).op.as_str(), "+" | "-" | "!" | "~"),
                    "Binary" => matches!(
                        s.node(node).op.as_str(),
                        "+" | "-"
                            | "*"
                            | "/"
                            | "%"
                            | "=="
                            | "!="
                            | "<"
                            | ">"
                            | "<="
                            | ">="
                            | "&&"
                            | "||"
                    ),
                    "Deref" => {
                        writes_cell
                            && s.role(node, "expr")
                                .is_some_and(|n| s.node(n).kind == "Ident")
                    }
                    "Assignment" => {
                        writes_cell
                            && s.group(node, "lhs")
                                .iter()
                                .all(|n| s.node(*n).kind == "Deref")
                    }
                    _ => false,
                }
        })
    }

    pub(super) fn worker_statement(
        &mut self,
        at: Ref,
        jobs: &mut Workers,
        depth: usize,
    ) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        if let Some(last)=jobs.consumed_through {
            if at==last { jobs.consumed_through=None; }
            return Some(true);
        }
        if jobs.is_empty() {
            if let Some(last)=self.worker_interval(at,depth+1){
                jobs.consumed_through=Some(last);
                return Some(true)
            }
        }
        if jobs.handles.is_empty() {
            if let Some(ok) = self.pool_stmt(at, &mut jobs.pool, depth) {
                return Some(ok);
            }
        }
        let member = |call, name| {
            s.node(call).kind == "Call"
                && s.role(call, "callee").is_some_and(|n| {
                    self.r.library_member(child(n), "core:thread").as_deref() == Some(name)
                })
        };
        if let ([name], [call]) = (s.group(at.node, "names"), s.group(at.node, "values")) {
            if s.role(*call, "callee")
                .is_some_and(|n| s.text(n).ends_with("create_and_start_with_poly_data"))
                && member(*call, "create_and_start_with_poly_data")
            {
                let recognized = self.step(at, depth)
                    && (|| {
                        if s.node(at.node).kind != "Declaration"
                            || !s.group(at.node, "attributes").is_empty()
                            || s.role(at.node, "type").is_some()
                            || !crate::scoped::names(s, at.node).is_empty()
                            || !(s.node(at.node).mutable || s.node(at.node).immutable)
                        {
                            return None;
                        }
                        let [address, callback] = s.group(*call, "args") else {
                            return None;
                        };
                        if s.node(*address).kind != "Unary" || s.node(*address).op != "&" {
                            return None;
                        }
                        let subscript = s.role(*address, "expr")?;
                        if s.node(subscript).kind != "Index" {
                            return None;
                        }
                        let base = child(s.role(subscript, "expr")?);
                        if !self.local(base, Local::Array) {
                            return None;
                        }
                        let array = self.r.symbols[self.r.symbol(base)?].reference;
                        let index = self
                            .shapes
                            .untyped_integer(child(s.role(subscript, "index")?), depth + 1)?;
                        // Thor negative indices count from the end. Normalize
                        // before comparing grants, even if an Odin-bounds file
                        // would instead trap at this access.
                        let index = if index < 0 {
                            let sym = &self.r.symbols[self.r.symbol(base)?];
                            let n = s.role(sym.annotation?, "len")?;
                            let length = self.shapes.untyped_integer(child(n), depth + 1)?;
                            length.checked_add(index).filter(|v| *v >= 0)?
                        } else {
                            index
                        };
                        if jobs.cells.contains(&(array, index))
                            || !self.callback_body(child(*callback), true, depth + 1)
                            || !self.bind(s.text(*name), Local::Worker)
                        {
                            return None;
                        }
                        jobs.handles.insert(at, (array, index));
                        jobs.cells.insert((array, index));
                        Some(())
                    })()
                    .is_some();
                if !recognized {
                    self.note(at, "Worker launch needs a known callback and an exclusive element distinct from every outstanding worker's storage.");
                }
                return Some(recognized);
            }
        }
        if jobs.is_empty() {
            return None;
        }
        let closed = self.step(at, depth)
            && (|| {
                if s.node(at.node).kind != "If"
                    || ["init", "else"]
                        .iter()
                        .any(|k| s.role(at.node, k).is_some())
                {
                    return None;
                }
                let cond = s.role(at.node, "cond")?;
                if s.node(cond).kind != "Binary"
                    || s.node(cond).op != "!="
                    || !self.r.native_builtin(child(s.role(cond, "right")?), "nil")
                {
                    return None;
                }
                let lhs = s.role(cond, "left")?;
                if s.node(lhs).kind != "Ident" {
                    return None;
                }
                let handle = self.r.symbols[self.r.symbol(child(lhs))?].reference;
                let cell = *jobs.handles.get(&handle)?;
                let body = s.role(at.node, "body")?;
                let [join, destroy] = s.node(body).children.as_ref() else {
                    return None;
                };
                for (stmt, name) in [(*join, "join"), (*destroy, "destroy")] {
                    let call = s.role(stmt, "expr")?;
                    let [arg] = s.group(call, "args") else {
                        return None;
                    };
                    if s.node(stmt).kind != "ExpressionStatement"
                        || !member(call, name)
                        || s.node(*arg).kind != "Ident"
                        || self.r.symbols[self.r.symbol(child(*arg))?].reference != handle
                    {
                        return None;
                    }
                }
                jobs.handles.remove(&handle);
                jobs.cells.remove(&cell);
                Some(())
            })()
            .is_some();
        if !closed {
            self.note(at, "A worker may still access its input here. Vet needs its join before other storage effects or a scope exit.");
        }
        Some(closed)
    }
}
