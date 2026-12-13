//! One iteration stands for any number of iterations. Projection expressions
//! cannot mutate the input, retain an address, or change the next iteration's
//! environment. Copied headers have narrower uses than fresh flat storage.
use super::*;

struct Bindings<'a> {
    scalars: &'a [&'a str],
    header: Option<&'a str>,
    outer: bool,
}

impl Check<'_, '_> {
    pub(super) fn project_collection(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let range = s.role(at.node, "loop")?;
        let input = r(s.role(at.node, "expr")?);
        let out = r(s.role(at.node, "output")?);
        let names = s.group(range, "names");
        if !matches!(names.len(), 1 | 2)
            || !names.iter().all(|n| s.node(*n).kind == "Ident")
            || s.role(range, "init").is_some()
            || !s.node(range).op.is_empty()
            || ["value_type", "index_type"].iter().any(|k| {
                s.role(range, k)
                    .is_some_and(|v| !values::number(self.r, r(v)))
            })
        {
            return None;
        }
        let rows = self.local(input, Local::InlineRows) || self.local(input, Local::RowHeaders);
        let maps = self.local(input, Local::MapHeaders);
        if rows || maps {
            if s.role(range, "value_type").is_some() {
                return None;
            }
        } else if !(self.readable_sequence(input)
            || (self.fixed_literal(input)
                || s.node(input.node).kind == "Binary"
                    && matches!(s.node(input.node).op.as_str(), "..<" | "..="))
                && self.assertion_operand(input, depth + 1))
        {
            return None;
        }
        // Resolve the source before shadowing its name with the induction variable.
        let item = s.text(names[0]);
        let vars = [item, names.get(1).map_or("", |n| s.text(*n))];
        let header = (rows || maps).then_some(item);
        let env = Bindings {
            scalars: &vars[usize::from(header.is_some())..names.len()],
            header,
            outer: true,
        };
        if s.role(at.node, "cond")
            .is_some_and(|v| !self.element_formula(r(v), &env, depth + 1))
        {
            return None;
        }
        let ty = s.role(at.node, "type");
        let key = s.role(at.node, "key");
        let spread = s.node(at.node).data["spread"] == true;
        let direct = s.node(out.node).kind == "Ident" && s.text(out.node) == item;
        let shape = match ty {
            None if !spread && rows && direct => Local::RowHeaders,
            None if !spread && s.node(out.node).kind == "Interpolation" => {
                Local::StringElements(out)
            }
            None => Local::SliceOwner,
            Some(t) if self.flat_slice_type(r(t), depth + 1) => Local::SliceOwner,
            Some(t) if self.owned_array_type(r(t), depth + 1) => Local::ArrayOwner,
            Some(t) if self.plain_set(r(t)) => Local::PlainSet,
            Some(t) => self.map_shape(r(t))?,
        };
        let ok = if spread {
            key.is_none()
                && direct
                && match shape {
                    Local::TextMap => maps,
                    Local::SliceOwner | Local::ArrayOwner | Local::PlainSet => rows,
                    _ => false,
                }
        } else {
            let key_ok = match shape {
                Local::PlainMap | Local::TextMap => {
                    key.is_some_and(|v| self.element_formula(r(v), &env, depth + 1))
                }
                _ => key.is_none(),
            };
            key_ok
                && match shape {
                    Local::StringElements(_) => s
                        .group(out.node, "args")
                        .iter()
                        .all(|v| self.element_formula(r(*v), &env, depth + 1)),
                    Local::RowHeaders => true,
                    Local::TextMap => self.shapes.constant_text(out, depth + 1),
                    _ => self.element_formula(out, &env, depth + 1),
                }
        };
        self.uses_runtime |= ok;
        ok.then_some(shape)
    }

    fn element_formula(&mut self, at: Ref, env: &Bindings<'_>, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let r = |node| Ref { node, ..at };
        let mut read = |key| {
            s.role(at.node, key)
                .is_some_and(|v| self.element_formula(r(v), env, depth + 1))
        };
        match n.kind.as_str() {
            "Ident" => {
                env.header != Some(s.text(at.node))
                    && (env.scalars.contains(&s.text(at.node))
                        || env.outer && self.local(at, Local::Scalar))
            }
            "Literal" => matches!(n.op.as_str(), "integer" | "float" | "rune"),
            "Binary"
                if matches!(
                    n.op.as_str(),
                    "+" | "-"
                        | "*"
                        | "/"
                        | "%"
                        | "%%"
                        | "=="
                        | "!="
                        | "<"
                        | "<="
                        | ">"
                        | ">="
                        | "&&"
                        | "||"
                ) =>
            {
                read("left") && read("right")
            }
            "Paren" => read("expr"),
            "Unary" if matches!(n.op.as_str(), "-" | "+" | "!" | "~") => read("expr"),
            "Call"
                if s.role(at.node, "callee")
                    .is_some_and(|c| self.r.native_builtin(r(c), "len"))
                    && matches!(s.group(at.node,"args"),[v] if s.node(*v).kind=="Ident" && env.header==Some(s.text(*v))) =>
            {
                true
            }
            "Call" if env.outer => self.projection_helper(at, env, false, depth + 1),
            "OrElse" if env.outer => {
                s.role(at.node, "x")
                    .is_some_and(|v| self.projection_helper(r(v), env, true, depth + 1))
                    && s.role(at.node, "y")
                        .is_some_and(|v| self.element_formula(r(v), env, depth + 1))
            }
            _ => false,
        }
    }

    // No captured facts cross the call, even for parameters with the same name.
    fn projection_helper(
        &mut self,
        at: Ref,
        env: &Bindings<'_>,
        optional: bool,
        depth: usize,
    ) -> bool {
        let Some(p) = self.called_body(at, depth + 1) else {
            return false;
        };
        let s = &self.r.sources[p.file];
        let r = |node| Ref { node, ..p };
        let (Some(sig), Some(body)) = (s.role(p.node, "type"), s.role(p.node, "body")) else {
            return false;
        };
        let Some(results) = s.role(sig, "results") else {
            return false;
        };
        let [ret] = s.node(body).children.as_ref() else {
            return false;
        };
        let args = self.r.sources[at.file].group(at.node, "args");
        let fields = &s.node(results).children;
        let values = s.group(*ret, "values");
        let params = crate::caller_metadata::params(s, sig);
        if procedure_directive(s.text(p.node))
            || s.node(*ret).kind != "Return"
            || params.len() != args.len()
            || fields.len() != 1 + usize::from(optional)
            || values.len() != fields.len()
            || !params
                .iter()
                .map(|(_, f)| *f)
                .chain(fields.iter().copied())
                .all(|f| {
                    s.group(f, "attributes").is_empty()
                        && s.role(f, "default").is_none()
                        && s.role(f, "type")
                            .is_some_and(|v| values::number(self.r, r(v)))
                })
            || optional
                && !s
                    .role(fields[1], "type")
                    .is_some_and(|v| self.r.native_builtin(r(v), "bool"))
            || !args
                .iter()
                .all(|v| self.element_formula(Ref { node: *v, ..at }, env, depth + 1))
        {
            return false;
        }
        let names: Vec<_> = params.iter().map(|(name, _)| s.text(*name)).collect();
        let inner = Bindings {
            scalars: &names,
            header: None,
            outer: false,
        };
        values
            .iter()
            .all(|v| self.element_formula(r(*v), &inner, depth + 1))
    }

    fn plain_set(&self, ty: Ref) -> bool {
        let s = &self.r.sources[ty.file];
        s.node(ty.node).kind == "SetType"
            && matches!(s.group(ty.node,"args"),[v] if values::number(self.r,Ref{node:*v,..ty}))
    }

    pub(super) fn map_shape(&self, ty: Ref) -> Option<Local> {
        let s = &self.r.sources[ty.file];
        if s.node(ty.node).kind != "MapType"
            || !values::number(
                self.r,
                Ref {
                    node: s.role(ty.node, "key")?,
                    ..ty
                },
            )
        {
            return None;
        }
        let v = Ref {
            node: s.role(ty.node, "value")?,
            ..ty
        };
        if values::number(self.r, v) {
            Some(Local::PlainMap)
        } else {
            self.r.native_builtin(v, "string").then_some(Local::TextMap)
        }
    }

    pub(super) fn collection_literal(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Compound" {
            return None;
        }
        let elems = s.group(at.node, "elems");
        let r = |node| Ref { node, ..at };
        if let Some(ty) = s.role(at.node, "type") {
            if self.plain_set(r(ty))
                && elems
                    .iter()
                    .all(|n| self.assertion_operand(r(*n), depth + 1))
            {
                self.uses_runtime = true;
                return Some(Local::PlainSet);
            }
            if s.node(ty).kind == "ArrayType"
                && s.role(ty, "len").is_none()
                && self.flat_slice_type(r(s.role(ty, "elem")?), depth + 1)
                && elems.iter().all(|n| {
                    self.step(r(*n), depth + 1)
                        && s.node(*n).kind == "Compound"
                        && s.role(*n, "type").is_none()
                        && s.group(*n, "elems")
                            .iter()
                            .all(|v| self.shapes.literal(r(*v), depth + 1))
                })
            {
                return Some(Local::InlineRows);
            }
        } else if self.fixed_literal(at)
            && !elems.is_empty()
            && elems.iter().all(|n| {
                (self.local(r(*n), Local::TextMap) || self.local(r(*n), Local::FrozenTextMap))
                    && self.deferred.contains(s.text(*n))
                    && self.step(r(*n), depth + 1)
            })
        {
            // Copying a map header borrows its table. Don't permit further
            // mutations (including growth) through any of the source owners.
            for n in elems {
                self.locals
                    .insert(s.text(*n).to_owned(), Local::FrozenTextMap);
            }
            return Some(Local::MapHeaders);
        }
        None
    }

    pub(super) fn collection_owner(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Ident"
            && matches!(
                self.locals.get(s.text(at.node)),
                Some(
                    Local::PlainMap
                        | Local::TextMap
                        | Local::FrozenTextMap
                        | Local::PlainSet
                        | Local::RowHeaders
                        | Local::StringElements(_)
                        | Local::SpentStrings
                )
            )
    }

    pub(super) fn map_read(&mut self, at: Ref, text: bool, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        s.node(at.node).kind == "Index"
            && s.role(at.node, "expr").is_some_and(|v| {
                if text {
                    self.local(r(v), Local::TextMap) || self.local(r(v), Local::FrozenTextMap)
                } else {
                    self.local(r(v), Local::PlainMap) || self.local(r(v),Local::MapInput) || self.local(r(v),Local::MapWorker)
                }
            })
            && s.role(at.node, "index")
                .is_some_and(|v| self.assertion_operand(r(v), depth + 1)
                    || !text && s.node(v).kind=="Compound" && self.expr(r(v),depth+1))
    }

    pub(super) fn collection_store(
        &mut self,
        dst: Ref,
        src: Ref,
        op: &str,
        depth: usize,
    ) -> Option<bool> {
        if self.local(dst, Local::PlainSet) {
            return Some(op == "+=" && self.assertion_operand(src, depth + 1));
        }
        let s = &self.r.sources[dst.file];
        if s.node(dst.node).kind != "Index" {
            return None;
        }
        let owner = Ref {
            node: s.role(dst.node, "expr")?,
            ..dst
        };
        let text = self.local(owner, Local::TextMap);
        if !text && !self.local(owner, Local::PlainMap) && !self.local(owner,Local::MapWorker) {
            return None;
        }
        // A value-only map loop borrows the table, including across nested
        // loops. Rehashing that table can invalidate the iterator itself.
        let ok = op == "=" && !self.array_in_range(owner)
            && self.map_read(dst, text, depth + 1)
            && if text {
                self.shapes.constant_text(src, depth + 1)
            } else {
                self.assertion_operand(src, depth + 1)
                    || s.node(src.node).kind=="Compound" && self.expr(src,depth+1)
            };
        if ok {
            self.coverage.checked(dst);
            self.uses_runtime = true;
        }
        Some(ok)
    }

    fn row_address(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        s.node(at.node).kind == "Call"
            && s.role(at.node, "callee")
                .is_some_and(|v| self.r.native_builtin(r(v), "raw_data"))
            && matches!(s.group(at.node,"args"),[v] if s.node(*v).kind=="Index"
                &&s.role(*v,"expr").is_some_and(|b|self.local(r(b),Local::InlineRows)||self.local(r(b),Local::RowHeaders))
                &&s.role(*v,"index").is_some_and(|i|self.assertion_operand(r(i),depth+1)))
    }

    pub(super) fn collection_comparison(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let (Some(a), Some(b)) = (s.role(at.node, "left"), s.role(at.node, "right")) else {
            return false;
        };
        let r = |node| Ref { node, ..at };
        if s.node(a).kind == "Call" && s.node(b).kind == "Call" {
            return self.row_address(r(a), depth + 1) && self.row_address(r(b), depth + 1);
        }
        [(a, b), (b, a)]
            .into_iter()
            .any(|(v, t)| match s.node(v).kind.as_str() {
                "Selector" => {
                    self.owned_string_field(r(v), depth + 1)
                        && self.shapes.constant_text(r(t), depth + 1)
                }
                "Index" => {
                    self.map_read(r(v), true, depth + 1)
                        && self.shapes.constant_text(r(t), depth + 1)
                }
                "Call" => {
                    s.role(v, "callee")
                        .is_some_and(|c| self.r.native_builtin(r(c), "type_of"))
                        && matches!(s.group(v,"args"),[x] if self.local(r(*x),Local::SliceOwner))
                        && self.flat_slice_type(r(t), depth + 1)
                }
                _ => false,
            })
    }
}

impl Check<'_, '_> {
    // A full traversal consumes the distinct string owners. An unconditional
    // release must be last, and earlier guards can only terminate the program.
    pub(super) fn release_strings(&mut self, at: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let src = s.role(at.node, "expr")?;
        if s.node(src).kind != "Ident" {
            return None;
        }
        let Local::StringElements(origin) = *self.locals.get(s.text(src))? else {
            return None;
        };
        let block = self.declaration_block(r(src))?;
        let [name] = s.group(at.node, "names") else {
            return Some(false);
        };
        if s.node(*name).kind != "Ident"
            || s.text(*name) == "_"
            || s.node(at.node).parent != Some(block.node)
            || !s.node(at.node).op.is_empty()
            || ["init", "index_type", "value_type"]
                .iter()
                .any(|k| s.role(at.node, k).is_some())
        {
            return Some(false);
        }
        let body = s.role(at.node, "body")?;
        if s.node(body).kind != "Block" {
            return Some(false);
        }
        let env = Bindings {
            header: Some(s.text(*name)),
            scalars: &[],
            outer: false,
        };
        let mut release = None;
        for &stmt in &s.node(body).children {
            if !self.step(r(stmt), depth + 1) || release.is_some() {
                return Some(false);
            }
            if let Some(v) = self.deleted_local(r(stmt)) {
                if s.text(v.node) != s.text(*name) {
                    return Some(false);
                }
                release = s.role(stmt, "expr");
                continue;
            }
            if s.node(stmt).kind != "If"
                || s.role(stmt, "init").is_some()
                || s.role(stmt, "else").is_some()
                || !self.element_formula(r(s.role(stmt, "cond")?), &env, depth + 1)
            {
                return Some(false);
            }
            let guard = s.role(stmt, "body")?;
            let [stop] = s.node(guard).children.as_ref() else {
                return Some(false);
            };
            let call = s.role(*stop, "expr")?;
            if s.node(guard).kind != "Block"
                || s.node(*stop).kind != "ExpressionStatement"
                || s.node(call).kind != "Call"
                || !self.r.native_builtin(r(s.role(call, "callee")?), "panic")
                || !matches!(s.group(call,"args"),[v] if s.node(*v).kind=="Literal"&&s.node(*v).op=="string")
            {
                return Some(false);
            }
        }
        let Some(call) = release else {
            return Some(false);
        };
        self.coverage.checked(r(call));
        self.locals
            .insert(s.text(src).to_owned(), Local::SpentStrings);
        // Don't grant cleanup credit if an intervening statement might exit.
        let decl = self
            .r
            .symbol(r(src))
            .map(|id| self.r.symbols[id].reference)?;
        let stmts = &s.node(block.node).children;
        let next = stmts.partition_point(|&n| s.node(n).span.start <= s.node(decl.node).span.start);
        for &n in &stmts[next..] {
            if n == at.node {
                self.coverage.checked(origin);
                if let Some(credit @ None) = self.coverage.reclaimed.get_mut(&origin) {
                    *credit = Some(true);
                }
                break;
            }
            if !self.step(r(n), depth + 1) {
                return Some(false);
            }
            if comment_group(s, n) {
                continue;
            }
            let deferred = s.node(n).kind == "Defer"
                && s.role(n, "stmt")
                    .and_then(|v| self.deleted_local(r(v)))
                    .and_then(|v| self.r.symbol(v))
                    .is_some_and(|id| self.r.symbols[id].reference == decl);
            if !deferred {
                break;
            }
        }
        Some(true)
    }
}
