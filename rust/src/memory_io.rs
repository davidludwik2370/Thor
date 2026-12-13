//! Synchronous SDK I/O on live files, fixed byte buffers, and unique byte
//! array results. No operation in this subset can store a file or a borrow.
use super::*;

impl Check<'_, '_> {
    pub(super) fn argument_list(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        matches!(s.node(at.node).kind.as_str(), "Selector" | "Ident")
            && s.text(at.node).rsplit('.').next() == Some("args")
            && self.r.library_member(at, "core:os").as_deref() == Some("args")
    }

    pub(super) fn argument_text(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Index"
            && s.role(at.node, "expr").is_some_and(|node| self.argument_list(Ref {node,..at}))
            && s.role(at.node, "index").is_some_and(|node| self.assertion_operand(Ref {node,..at}, depth + 1))
    }

    pub(super) fn literal_strings(&mut self, mut at: Ref, mut depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        while s.node(at.node).kind == "Paren" {
            if !self.step(at, depth) {return false;}
            let Some(node) = s.role(at.node,"expr") else {return false;};
            at.node = node;
            depth += 1;
        }
        s.node(at.node).kind == "Compound"
            && s.role(at.node,"type").is_some_and(|ty| s.node(ty).kind == "ArrayType" &&
                s.node(ty).op.is_empty() && s.role(ty,"len").is_none() &&
                s.role(ty,"elem").is_some_and(|node| self.r.native_builtin(Ref {node,..at},"string")))
            && s.group(at.node,"elems").iter().all(|&node| self.static_text(Ref {node,..at}, depth + 1))
    }

    pub(super) fn bytes(&self, at: Ref) -> bool {
        self.local(at, Local::Bytes) || self.local(at, Local::ResultBytes)
    }

    pub(super) fn live_file(&self, at: Ref) -> bool {
        self.local(at, Local::File)
            || self.local(at, Local::BorrowedFile)
            || self.r.library_member(at, "core:os").as_deref() == Some("stdin")
    }

    pub(super) fn byte_result_names(&self, at: Ref) -> Option<(NodeId, NodeId)> {
        let s = &self.r.sources[at.file];
        let sig = s.role(at.node, "type")?;
        let list = s.role(sig, "results")?;
        let [first, second] = s.node(list).children.as_ref() else {
            return None;
        };
        let field = |id: NodeId| {
            let [name] = s.group(id, "names") else { return None };
            (s.node(id).kind == "Field" && s.role(id, "default").is_none() && s.group(id, "attributes").is_empty())
                .then_some((*name, s.role(id, "type")?))
        };
        let (data, ty) = field(*first)?;
        let (err, status) = field(*second)?;
        (s.node(ty).kind == "DynamicArrayType"
            && s.node(ty).op.is_empty()
            && s.role(ty, "capacity").is_none()
            && self.r.native_builtin(
                Ref {
                    node: s.role(ty, "elem")?,
                    ..at
                },
                "byte",
            )
            && self.r.library_member(Ref { node: status, ..at }, "core:os").as_deref() == Some("Error"))
        .then_some((data, err))
    }

    // On the failed-open edge no use of the handle is permitted. Recognize
    // only reporting the error and immediately terminating or returning.
    fn guarded_open(&self, at: Ref, err: NodeId) -> bool {
        let s = &self.r.sources[at.file];
        let Some(parent) = s.node(at.node).parent else {
            return false;
        };
        if s.node(parent).kind != "Block" {
            return false;
        }
        let Some(guard) = s
            .node(parent)
            .children
            .iter()
            .skip_while(|n| **n != at.node)
            .skip(1)
            .find(|n| !comment_group(s, **n))
            .copied()
        else {
            return false;
        };
        if s.node(guard).kind != "If" || s.role(guard, "init").is_some() || s.role(guard, "else").is_some() {
            return false;
        }
        let (Some(cond), Some(body)) = (s.role(guard, "cond"), s.role(guard, "body")) else {
            return false;
        };
        if s.node(cond).kind != "Binary"
            || s.node(cond).op != "!="
            || s.node(body).kind != "Block"
            || !s
                .role(cond, "left")
                .is_some_and(|n| s.node(n).kind == "Ident" && s.text(n) == s.text(err))
            || !s
                .role(cond, "right")
                .is_some_and(|n| self.r.native_builtin(Ref { node: n, ..at }, "nil"))
        {
            return false;
        }
        let mut stmts = s.node(body).children.iter().copied().filter(|n| !comment_group(s, *n));
        let Some(last) = stmts.next_back() else { return false };
        let sdk_call = |stmt: NodeId, lib: &str, name: &str| {
            let call = s.role(stmt, "expr")?;
            (s.node(stmt).kind == "ExpressionStatement"
                && s.node(call).kind == "Call"
                && self
                    .r
                    .library_member(
                        Ref {
                            node: s.role(call, "callee")?,
                            ..at
                        },
                        lib,
                    )
                    .as_deref()
                    == Some(name))
            .then_some(call)
        };
        (s.node(last).kind == "Return" && s.group(last, "values").is_empty()
            || sdk_call(last, "core:os", "exit").is_some_and(
                |call| matches!(s.group(call,"args"),[n] if s.node(*n).kind=="Literal" && s.node(*n).op=="integer"),
            ))
            && stmts.all(|stmt| {
                sdk_call(stmt, "core:fmt", "eprintln").is_some_and(|call| {
                    s.group(call, "args").iter().all(|n| {
                        s.node(*n).kind == "Literal" || s.node(*n).kind == "Ident" && s.text(*n) == s.text(err)
                    })
                })
            })
    }

    pub(super) fn io_declaration(&mut self, at: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        if s.role(at.node, "type").is_some() {
            return None;
        }
        let [value] = s.group(at.node, "values") else {
            return None;
        };
        let names = s.group(at.node, "names");
        if let [name] = names {
            if s.node(*value).kind == "Slice" && s.role(*value, "expr").is_some_and(|n| self.bytes(r(n)) || self.local(r(n),Local::ByteView)) {
                return Some(
                    ["low", "high"]
                        .iter()
                        .all(|k| s.role(*value, k).is_none_or(|n| self.expr(r(n), depth + 1)))
                        && self.bind(s.text(*name), Local::ByteView),
                );
            }
        }
        let [first, second] = names else { return None };
        if s.node(*value).kind != "Call" {
            return None;
        }
        let callee = r(s.role(*value, "callee")?);
        let args = s.group(*value, "args");
        let kind = match self.r.library_member(callee, "core:os").as_deref() {
            // A read error can still carry a partial, owned buffer. Never
            // use success as a precondition for tracking the result or its free.
            Some("read_entire_file" | "read_entire_file_from_path") => {
                if !matches!(args,[path,allocator] if s.node(*allocator).kind=="Selector"
                    && s.text(*allocator)=="context.allocator" && self.text_value(r(*path),depth+1)) {
                    return Some(false);
                }
                self.coverage.checked(r(*value));
                Local::Bytes
            }
            Some("open") => {
                if !matches!(args,[p] if self.text_value(r(*p),depth+1) || s.node(*p).kind=="Index"
                    && s.role(*p,"expr").is_some_and(|n| self.r.library_member(r(n),"core:os").as_deref()==Some("args"))
                    && s.role(*p,"index").is_some_and(|n|self.expr(r(n),depth+1)))
                    || !self.guarded_open(at, *second)
                {
                    return Some(false);
                }
                Local::File
            }
            Some("read") => {
                if !matches!(args,[f,b] if self.live_file(r(*f)) && self.buffer_view(r(*b),depth+1)) {
                    return Some(false);
                }
                Local::Scalar
            }
            _ if self.r.native_builtin(callee, "append") => {
                if !matches!(args,[ptr,b] if s.text(*first)=="_" && s.node(*ptr).op=="&"
                    && s.role(*ptr,"expr").is_some_and(|n|self.local(r(n),Local::ResultBytes))
                    && self.buffer_view(r(*b),depth+1) && !self.locals.values().any(|v| *v==Local::ByteView))
                {
                    return Some(false);
                }
                Local::Scalar
            }
            _ => {
                let p = *self.procedures.get(&self.shapes.procedure(callee, depth + 1)?)?;
                self.byte_result_names(p)?;
                if !self.helper(p, args, r(*value), depth + 1) {
                    return Some(false);
                }
                Local::Bytes
            }
        };
        Some((s.text(*first) == "_" || self.bind(s.text(*first), kind)) && self.bind(s.text(*second), Local::ReadError))
    }

    pub(super) fn defer_file(&mut self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        let Some(call) = s.role(at.node, "stmt").and_then(|n| s.role(n, "expr")) else {
            return false;
        };
        let [file] = s.group(call, "args") else { return false };
        let f = Ref { node: *file, ..at };
        s.node(call).kind == "Call"
            && s.role(call, "callee")
                .is_some_and(|n| self.r.library_member(Ref { node: n, ..at }, "core:os").as_deref() == Some("close"))
            && self.local(f, Local::File)
            && self.r.symbol(f).is_some_and(|i| {
                let sym = &self.r.symbols[i];
                sym.reference.file == at.file && s.node(sym.reference.node).parent == s.node(at.node).parent
            })
            && self.deferred.insert(s.text(*file).into())
    }

    // Keep the arithmetic in the checked slice operator. A prefix such as
    // bytes[offset:][:4] cannot reach the native call on a three-byte suffix.
    fn span(&mut self, at: Ref, width: usize, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        if s.node(at.node).kind != "Slice" {
            return false;
        }
        let Some(mut base) = s.role(at.node, "expr") else {
            return false;
        };
        if s.node(base).kind == "Slice" {
            if !["low", "high"]
                .iter()
                .all(|k| s.role(base, k).is_none_or(|n| self.expr(r(n), depth + 1)))
            {
                return false;
            }
            let Some(inner) = s.role(base, "expr") else {
                return false;
            };
            base = inner;
        }
        let number = |n: NodeId| {
            (s.node(n).kind == "Literal" && s.node(n).op == "integer")
                .then(|| s.text(n).parse::<usize>().ok())
                .flatten()
        };
        let lo = s.role(at.node, "low").map_or(Some(0), number);
        (self.bytes(r(base)) || self.local(r(base), Local::Buffer) || self.local(r(base), Local::ByteView))
            && s.role(at.node, "high")
                .and_then(number)
                .zip(lo)
                .is_some_and(|(hi, lo)| hi.checked_sub(lo) == Some(width))
    }

    pub(super) fn io_call(&mut self, at: Ref, callee: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let args = s.group(at.node, "args");
        let name = s.text(callee.node).rsplit('.').next().unwrap_or("");
        match (name, args) {
            ("len", [a]) if self.r.native_builtin(callee, "len") => {
                self.bytes(r(*a))
                    || self.local(r(*a), Local::ByteView)
                    || self.local(r(*a), Local::Buffer)
                    || self.r.library_member(r(*a), "core:os").as_deref() == Some("args")
            }
            ("printf" | "printfln", [fmt, args @ ..]) if self.r.library_member(callee, "core:fmt").as_deref() == Some(name) => {
                let spelling = s.text(*fmt);
                // Match each conversion to its argument. A string view is
                // borrowed only during this synchronous, resolved SDK call.
                // Dynamic verbs and format escapes need a richer contract.
                if s.node(*fmt).kind != "Literal" || s.node(*fmt).op != "string"
                    || spelling.len() > 4096
                    || !spelling.split('\\').skip(1).all(|part| part.starts_with(['n', 't', 'r'])) {
                    return false;
                }
                let mut args = args.iter();
                let mut rest = spelling;
                while let Some((_, suffix)) = rest.split_once('%') {
                    if let Some(tail) = suffix.strip_prefix('%') {
                        rest = tail;
                        continue;
                    }
                    let Some(&arg) = args.next() else { return false };
                    if suffix.starts_with('s') || suffix.starts_with('v') {
                        if !(self.text_value(r(arg), depth + 1) || suffix.starts_with('v') && self.expr(r(arg),depth+1)) {return false;}
                    } else {
                        // Only literal widths and precisions. A star or an
                        // argument index would change the consumption order.
                        let decimal = |v: &str| {
                            let digits = v.bytes().take_while(u8::is_ascii_digit).count();
                            (digits <= 2).then_some(digits)
                        };
                        let Some(width) = decimal(suffix) else { return false };
                        let mut verb = &suffix[width..];
                        if let Some(tail) = verb.strip_prefix('.') {
                            let Some(precision @ 1..) = decimal(tail) else { return false };
                            verb = &tail[precision..];
                        }
                        if !verb.starts_with(['x','v','d','f','e','g']) || !self.expr(r(arg), depth + 1) {return false;}
                    }
                    rest = suffix;
                }
                args.next().is_none()
            }
            ("max", [a]) => self.r.native_builtin(callee, "max") && self.r.native_builtin(r(*a), "int"),
            ("exit", [a]) => {
                self.r.library_member(callee, "core:os").as_deref() == Some("exit") && self.expr(r(*a), depth + 1)
            }
            ("rotate_left32", [x, y]) => {
                self.r.library_member(callee, "core:math/bits").as_deref() == Some(name)
                    && self.expr(r(*x), depth + 1)
                    && self.expr(r(*y), depth + 1)
            }
            ("unchecked_put_u64le" | "unchecked_put_u32le", [view, x]) => {
                self.r.library_member(callee, "core:encoding/endian").as_deref() == Some(name)
                    && self.span(r(*view), if name == "unchecked_put_u64le" { 8 } else { 4 }, depth + 1)
                    && (self.local(r(*x), Local::Scalar) || s.node(*x).kind == "Literal" && s.node(*x).op == "integer")
            }
            ("unchecked_get_u32le", [view]) => {
                self.r.library_member(callee, "core:encoding/endian").as_deref() == Some(name)
                    && self.span(r(*view), 4, depth + 1)
            }
            _ => false,
        }
    }

    pub(super) fn resize_status(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        if s.node(at.node).kind != "Call"
            || !s
                .role(at.node, "callee")
                .is_some_and(|n| self.r.native_builtin(r(n), "resize"))
        {
            return false;
        }
        // Do not relocate inside an argument or index expression: a sibling
        // expression may already hold an unnamed view. Require a terminating
        // failure branch before accepting any use of the resized owner.
        let Some(compare) = s.node(at.node).parent else {
            return false;
        };
        let Some(guard) = s.node(compare).parent else {
            return false;
        };
        let Some(body) = s.role(guard, "body") else {
            return false;
        };
        let last = if s.node(body).kind == "Block" {
            let Some(n) = s.node(body).children.iter().rev().find(|n| !comment_group(s, **n)) else {
                return false;
            };
            *n
        } else {
            body
        };
        let ok = s.node(compare).kind == "Binary"
            && s.node(compare).op == "!="
            && s.node(guard).kind == "If"
            && s.role(guard, "cond") == Some(compare)
            && (s.node(last).kind == "Return"
                || s.role(last, "expr").is_some_and(|n| {
                    s.node(n).kind == "Call"
                        && s.role(n, "callee")
                            .is_some_and(|c| self.r.library_member(r(c), "core:os").as_deref() == Some("exit"))
                }))
            && !self.locals.values().any(|v| *v == Local::ByteView)
            && matches!(s.group(at.node,"args"),[ptr,len] if s.node(*ptr).kind=="Unary" && s.node(*ptr).op=="&"
                && s.role(*ptr,"expr").is_some_and(|n|self.bytes(r(n))) && self.expr(r(*len),depth+1));
        if ok { self.coverage.checked(at); }
        ok
    }
}
