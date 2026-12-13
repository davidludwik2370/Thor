//! Prove small collection transfers under both outcomes of a single-element
//! append. A successful append copies the element header. At each return the
//! destination must not share a freed leaf or a token still held by the source.
use super::*;
enum Input {
    Tail(usize),
    Record(usize, Ref),
}
struct Transfer {
    input: Input,
    dest: usize,
    elem: Ref,
    success: bool,
    count: Option<usize>,
    appended: bool,
    popped: bool,
    freed: HashSet<Vec<String>>,
    returned: bool,
}
impl Transfer {
    fn good_exit(&self) -> bool {
        !(self.appended
            && self.success
            && (!self.freed.is_empty() || matches!(self.input, Input::Tail(_)) && !self.popped))
    }
}

impl Check<'_, '_> {
    fn last_record_use(&mut self, owner: Ref, call: Ref, depth: usize) -> bool {
        let s = &self.r.sources[call.file];
        let Some(sym) = self.r.symbol(owner) else {
            return false;
        };
        let Some(block) = self.declaration_block(owner) else {
            return false;
        };
        let Some(stmt) = s.node(call.node).parent else {
            return false;
        };
        if block.file != call.file
            || s.node(stmt).parent != Some(block.node)
            || !matches!(
                s.node(stmt).kind.as_str(),
                "Declaration" | "ExpressionStatement" | "Assignment"
            )
            || s.node(stmt).kind == "Assignment"
                && !matches!(s.group(stmt,"lhs"),[id] if s.node(*id).kind=="Ident")
        {
            return false;
        }
        // Same lexical block prevents reusing one owner on the next loop
        // iteration. Earlier escapes, including defers, are not valid owner uses.
        let siblings = &s.node(block.node).children;
        let Some(pos) = siblings.iter().position(|&n| n == stmt) else {
            return false;
        };
        for n in siblings[pos + 1..]
            .iter()
            .copied()
            .flat_map(|n| std::iter::once(n).chain(s.descendants(n)))
        {
            if !self.step(Ref { node: n, ..call }, depth + 1) {
                return false;
            }
            if s.node(n).kind == "Ident"
                && s.text(n) == s.text(owner.node)
                && self.r.symbol(Ref { node: n, ..call }) == Some(sym)
            {
                return false;
            }
        }
        true
    }

    pub(super) fn transfer_call(&mut self, at: Ref, depth: usize) -> Option<bool> {
        let c = &self.r.sources[at.file];
        let [a, b] = c.group(at.node, "args") else {
            return None;
        };
        let r = |node| Ref { node, ..at };
        let root = |n| {
            (c.node(n).kind == "Unary" && c.node(n).op == "&")
                .then(|| c.role(n, "expr"))
                .flatten()
                .map(r)
        };
        let first = root(*a)?;
        let elem = self.nested_root(first)?;
        let second = root(*b).and_then(|v| self.nested_root(v).map(|ty| (v, ty)));
        let record = match self.locals.get(c.text(*b)) {
            Some(Local::NestedOwner(t)) if c.node(*b).kind == "Ident" => Some(*t),
            _ => None,
        };
        if second.is_none() && record.is_none() {
            return None;
        }
        // A second argument must not move backing storage after an earlier
        // argument has already taken its address.
        let parent = c.node(at.node).parent?;
        if !match c.node(parent).kind.as_str() {
            "If" => c.role(parent, "cond") == Some(at.node),
            "Assignment" => {
                c.group(parent, "rhs") == [at.node]
                    && matches!(c.group(parent,"lhs"),[n] if c.node(*n).kind=="Ident")
            }
            "Declaration" => {
                c.group(parent, "values") == [at.node] && c.group(parent, "names").len() == 1
            }
            "ExpressionStatement" => c.role(parent, "expr") == Some(at.node),
            _ => false,
        } {
            return Some(false);
        }
        let proc = self.called_body(at, depth + 1)?;
        let s = &self.r.sources[proc.file];
        let rf = |node| Ref { node, ..proc };
        let sig = s.role(proc.node, "type")?;
        let mut params = Vec::new();
        for &f in s.node(s.role(sig, "params")?).children.iter() {
            if !self.step(rf(f), depth + 1)
                || s.node(f).kind != "Field"
                || s.role(f, "default").is_some()
                || !s.group(f, "attributes").is_empty()
                || s.node(f).data["variadic"] == true
                || s.node(f).data["using_field"] == true
            {
                return Some(false);
            }
            for &n in s.group(f, "names") {
                params.push((self.r.symbol(rf(n))?, rf(s.role(f, "type")?)))
            }
        }
        let [(pa, ta), (pb, tb)] = params.as_slice() else {
            return Some(false);
        };
        let [result] = s.node(s.role(sig, "results")?).children.as_ref() else {
            return Some(false);
        };
        if !s
            .role(*result, "type")
            .is_some_and(|t| self.r.native_builtin(rf(t), "bool"))
            || s.role(*result, "default").is_some()
            || procedure_directive(s.text(proc.node))
            || !self.mutable_nested_slot(first, depth + 1)
        {
            return Some(false);
        }
        let mut ptr_elem = |t: Ref| {
            (s.node(t.node).kind == "PointerType")
                .then(|| s.role(t.node, "elem"))
                .flatten()
                .and_then(|n| self.nested_array_element(rf(n), depth + 1))
        };
        if ptr_elem(*ta) != Some(elem) {
            return Some(false);
        }
        let two = if let Some((v, ty)) = second {
            if ty != elem
                || ptr_elem(*tb) != Some(elem)
                || self.r.symbol(v) == self.r.symbol(first)
                || !self.mutable_nested_slot(v, depth + 1)
            {
                return Some(false);
            }
            true
        } else {
            if self.aggregate_definition(*tb, depth + 1) != record
                || !self.last_record_use(r(*b), at, depth + 1)
            {
                return Some(false);
            }
            false
        };
        let body = rf(s.role(proc.node, "body")?);
        let verified=[false, true].into_iter().all(|success| {
            let mut state = Transfer {
                input: if two {
                    Input::Tail(*pa)
                } else {
                    Input::Record(*pb, record.unwrap())
                },
                dest: if two { *pb } else { *pa },
                elem,
                success,
                count: None,
                appended: false,
                popped: false,
                freed: HashSet::new(),
                returned: false,
            };
            self.transfer_stmt(body, &mut state, depth + 1) && state.returned && state.good_exit()
        });
        if verified && !two {self.cleanup_transfer(r(*b),at);}
        Some(verified)
    }

    fn transfer_stmt(&mut self, at: Ref, t: &mut Transfer, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let symbol = |n| {
            (s.node(n).kind == "Ident")
                .then(|| self.r.symbol(r(n)))
                .flatten()
        };
        let builtin = |c, n| {
            s.node(c).kind == "Call"
                && s.role(c, "callee")
                    .is_some_and(|v| self.r.native_builtin(r(v), n))
        };
        let tail = match t.input {
            Input::Tail(i) => Some(i),
            _ => None,
        };
        let src = |n| tail.is_some() && symbol(n) == tail;
        let contents = |n| s.node(n).kind == "Deref" && s.role(n, "expr").is_some_and(src);
        let length = |n| builtin(n, "len") && matches!(s.group(n,"args"),[v] if contents(*v));
        let integer =
            |n, k: &str| s.node(n).kind == "Literal" && s.node(n).op == "integer" && s.text(n) == k;
        match s.node(at.node).kind.as_str() {
            "Other" => comment_group(s, at.node),
            "Block" => s
                .node(at.node)
                .children
                .iter()
                .all(|&n| t.returned || self.transfer_stmt(r(n), t, depth + 1)),
            "Return" => {
                let [value] = s.group(at.node, "values") else {
                    return false;
                };
                if !(self.r.native_builtin(r(*value), "true")
                    || self.r.native_builtin(r(*value), "false"))
                    || !t.good_exit()
                {
                    return false;
                }
                t.returned = true;
                self.coverage.checked(r(*value));
                self.coverage.checked(at);
                true
            }
            "If" => {
                if s.role(at.node, "init").is_some() || s.role(at.node, "else").is_some() {
                    return false;
                }
                let (Some(cond), Some(body)) = (s.role(at.node, "cond"), s.role(at.node, "body"))
                else {
                    return false;
                };
                if s.node(cond).kind != "Binary" {
                    return false;
                }
                let (Some(l), Some(rhs)) = (s.role(cond, "left"), s.role(cond, "right")) else {
                    return false;
                };
                if t.count.is_some()
                    && symbol(l) == t.count
                    && integer(rhs, "1")
                    && matches!(s.node(cond).op.as_str(), "==" | "!=")
                {
                    return (t.success != (s.node(cond).op == "=="))
                        || self.transfer_stmt(r(body), t, depth + 1);
                }
                // Before any copy, either an empty source or identical headers
                // can be rejected. Both exits leave the invariant unchanged.
                let empty = |n| {
                    s.node(n).kind == "Binary"
                        && s.node(n).op == "=="
                        && s.role(n, "left").is_some_and(length)
                        && s.role(n, "right").is_some_and(|v| integer(v, "0"))
                };
                let same = |n| {
                    s.node(n).kind == "Binary"
                        && s.node(n).op == "=="
                        && s.role(n, "left").is_some_and(src)
                        && s.role(n, "right")
                            .is_some_and(|v| symbol(v) == Some(t.dest))
                };
                let ret = if s.node(body).kind == "Block" {
                    let [ret] = s.node(body).children.as_ref() else {
                        return false;
                    };
                    *ret
                } else {
                    body
                };
                !t.appended
                    && (empty(cond)
                        || same(cond)
                        || s.node(cond).op == "||" && same(l) && empty(rhs))
                    && s.node(ret).kind == "Return"
                    && matches!(s.group(ret,"values"),[b] if self.r.native_builtin(r(*b),"false"))
            }
            "Declaration" => {
                if t.appended
                    || !s.group(at.node, "attributes").is_empty()
                    || s.role(at.node, "type").is_some()
                    || !crate::scoped::names(s, at.node).is_empty()
                {
                    return false;
                }
                let [count, ignore] = s.group(at.node, "names") else {
                    return false;
                };
                let [call] = s.group(at.node, "values") else {
                    return false;
                };
                let [dest, value] = s.group(*call, "args") else {
                    return false;
                };
                if s.text(*ignore) != "_"
                    || !builtin(*call, "append")
                    || symbol(*dest) != Some(t.dest)
                {
                    return false;
                }
                let ok = match t.input {
                    Input::Tail(_) => {
                        s.node(*value).kind == "Index"
                            && s.role(*value, "expr").is_some_and(contents)
                            && s.role(*value, "index").is_some_and(|n| {
                                s.node(n).kind == "Binary"
                                    && s.node(n).op == "-"
                                    && s.role(n, "left").is_some_and(length)
                                    && s.role(n, "right").is_some_and(|v| integer(v, "1"))
                            })
                    }
                    Input::Record(id, ty) => {
                        t.freed.is_empty()
                            && (symbol(*value) == Some(id) && t.elem == ty
                                || self.record_payload(r(*value), t.elem, id, ty, depth + 1))
                    }
                };
                t.count = symbol(*count);
                t.appended = true;
                ok && t.count.is_some()
            }
            "Assignment" => {
                let [call] = s.group(at.node, "rhs") else {
                    return false;
                };
                if !t.appended
                    || t.popped
                    || s.node(at.node).op != "="
                    || !matches!(s.group(at.node,"lhs"),[lhs] if s.text(*lhs)=="_")
                    || !builtin(*call, "pop")
                    || !matches!(s.group(*call,"args"),[a] if src(*a))
                {
                    return false;
                }
                // The checked tail index evaluated by append establishes a
                // nonempty source even if the destination allocation failed.
                t.popped = true;
                true
            }
            "ExpressionStatement" => {
                let Input::Record(id, ty) = t.input else {
                    return false;
                };
                let Some(c) = s.role(at.node, "expr") else {
                    return false;
                };
                let [arg] = s.group(c, "args") else {
                    return false;
                };
                let mut path = Vec::new();
                builtin(c, "delete")
                    && (!t.appended || !t.success)
                    && self
                        .field_path(r(*arg), id, ty, depth + 1, &mut path)
                        .is_some_and(|field| self.owned_array_type(field, depth + 1))
                    && t.freed.insert(path)
            }
            _ => false,
        }
    }

    fn record_payload(&mut self, at: Ref, elem: Ref, id: usize, ty: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let rec = &self.r.sources[elem.file];
        if s.node(at.node).kind != "Compound"
            || s.role(at.node, "type").is_some_and(|node| {
                self.aggregate_definition(Ref { node, ..at }, depth + 1) != Some(elem)
            })
        {
            return false;
        }
        let Some(fields) = rec.role(elem.node, "fields") else {
            return false;
        };
        let mut ordered = Vec::new();
        for &f in rec.node(fields).children.iter() {
            if !self.step(Ref { node: f, ..elem }, depth + 1) {
                return false;
            }
            if let Some(t) = rec.role(f, "type") {
                for &name in rec.group(f, "names") {
                    ordered.push((rec.text(name), Ref { node: t, ..elem }))
                }
            }
        }
        let mut copied = false;
        for (&v, index) in s.group(at.node, "elems").iter().zip(0..) {
            let (field, value) = if s.node(v).kind == "FieldValue" {
                let (Some(f), Some(x)) = (s.role(v, "field"), s.role(v, "value")) else {
                    return false;
                };
                if s.node(f).kind != "Ident" {
                    return false;
                }
                (self.record_field(elem, s.text(f), depth + 1), x)
            } else {
                (ordered.get(index).map(|(_, t)| *t), v)
            };
            let Some(f) = field else { return false };
            let actual = Ref { node: value, ..at };
            if s.node(value).kind == "Ident" && self.r.symbol(actual) == Some(id) {
                if copied || self.aggregate_definition(f, depth + 1) != Some(ty) {
                    return false;
                }
                copied = true;
            } else if !self.shapes.plain(f, depth + 1) || !self.shapes.literal(actual, depth + 1) {
                return false;
            }
        }
        copied
    }
}
