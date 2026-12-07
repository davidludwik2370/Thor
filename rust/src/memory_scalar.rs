//! Scalar-only blocks and loops cannot change the ownership state. Check both
//! arms and the loop body once, regardless of their arithmetic or trip count.
//! A failure here falls back to the ordinary path proof and its diagnostic.
use super::*;

pub(super) fn main(r: &Resolver<'_>, proc: Ref, procedures: &HashMap<Ref, Ref>) -> bool {
    let mut check = Check {
        r,
        procedures,
        locals: HashMap::new(),
        declared: Vec::new(),
        remaining: 4096,
    };
    let s = &r.sources[proc.file];
    // Check exactly the conventional parameterless, resultless entry point.
    let Some(typ) = s.role(proc.node, "type") else {
        return false;
    };
    if s.role(typ, "results").is_some()
        || !s.role(typ, "params").is_some_and(|p| s.node(p).children.is_empty())
        || has_directive(s.text(proc.node), &[])
    {
        return false;
    }
    s.role(proc.node, "body")
        .is_some_and(|n| check.stmt(Ref { node: n, ..proc }, 0))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Local {
    Scalar,
    Buffer,
    Text,
    ReadError,
}

struct Check<'a, 's> {
    r: &'a Resolver<'s>,
    procedures: &'a HashMap<Ref, Ref>,
    locals: HashMap<String, Local>,
    declared: Vec<String>,
    remaining: usize,
}
impl Check<'_, '_> {
    fn step(&mut self, depth: usize) -> bool {
        if depth > 80 || self.remaining == 0 {
            return false;
        }
        self.remaining -= 1;
        true
    }
    fn numeric(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Ident"
            && matches!(
                s.text(at.node),
                "bool" | "int" | "uint" | "u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "u64" | "i64" | "f32" | "f64"
            )
            && self.r.native_builtin(at, s.text(at.node))
    }
    fn pure_scalar_call(&self, proc: Ref, count: usize) -> bool {
        let s = &self.r.sources[proc.file];
        if s.node(proc.node).data["pure"] != true {
            return false;
        }
        let Some(typ) = s.role(proc.node, "type") else {
            return false;
        };
        let (Some(params), Some(results)) = (s.role(typ, "params"), s.role(typ, "results")) else {
            return false;
        };
        if has_directive(s.text(typ), &[]) || s.node(results).children.len() != 1 {
            return false;
        }
        let scalar_field = |f: NodeId| {
            s.node(f).kind == "Field"
                && s.role(f, "default").is_none()
                && s.group(f, "attributes").is_empty()
                && s.role(f, "type").is_some_and(|n| self.numeric(Ref { node: n, ..proc }))
        };
        s.node(params).children.iter().all(|f| scalar_field(*f))
            && s.node(params)
                .children
                .iter()
                .map(|f| s.group(*f, "names").len())
                .sum::<usize>()
                == count
            && scalar_field(s.node(results).children[0])
    }
    fn local(&self, at: Ref, kind: Local) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Ident" && self.locals.get(s.text(at.node)) == Some(&kind)
    }
    fn bind(&mut self, name: &str, kind: Local) -> bool {
        if self.locals.contains_key(name) {
            return false;
        }
        self.locals.insert(name.into(), kind);
        self.declared.push(name.to_owned());
        true
    }
    fn restore(&mut self, depth: usize) {
        for name in self.declared.drain(depth..) {
            self.locals.remove(&name);
        }
    }
    fn scoped_stmt(&mut self, at: Ref, depth: usize) -> bool {
        let mark = self.declared.len();
        let verified = self.stmt(at, depth);
        self.restore(mark);
        verified
    }
    fn buffer_view(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Slice"
            && s.role(at.node, "expr")
                .is_some_and(|node| self.local(Ref { node, ..at }, Local::Buffer))
            && ["low", "high"].iter().all(|key| {
                s.role(at.node, key)
                    .is_none_or(|node| self.expr(Ref { node, ..at }, depth + 1))
            })
    }
    fn text_value(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        self.local(at, Local::Text)
            || s.node(at.node).kind == "Literal" && s.node(at.node).op == "string"
            || s.node(at.node).kind == "Call"
                && s.role(at.node, "callee")
                    .is_some_and(|node| self.r.native_builtin(Ref { node, ..at }, "string"))
                && matches!(s.group(at.node,"args"),[node] if self.buffer_view(Ref{node:*node,..at},depth+1))
    }
    fn stdin_read(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Call"
            && s.role(at.node, "callee")
                .is_some_and(|node| self.r.library_member(Ref { node, ..at }, "core:os").as_deref() == Some("read"))
            && matches!(s.group(at.node,"args"),[file,view] if self.r.library_member(Ref{node:*file,..at},"core:os").as_deref()==Some("stdin")
                && self.buffer_view(Ref{node:*view,..at}, depth+1))
    }
    fn expr(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |key| s.role(at.node, key).map(|node| Ref { node, ..at });
        match n.kind.as_str() {
            "Literal" => match n.op.as_str() {
                "integer" => s.text(at.node).replace('_', "").parse::<u64>().is_ok(),
                "float" | "rune" => true,
                _ => false,
            },
            "Ident" => {
                self.local(at, Local::Scalar) || self.r.native_builtin(at, "true") || self.r.native_builtin(at, "false")
            }
            "Paren" | "Unary" if n.kind == "Paren" || matches!(n.op.as_str(), "+" | "-" | "!" | "~") => {
                child("expr").is_some_and(|v| self.expr(v, depth + 1))
            }
            "Binary"
                if matches!(n.op.as_str(), "==" | "!=")
                    && child("left").is_some_and(|v| self.local(v, Local::ReadError)) =>
            {
                child("right").is_some_and(|v| self.r.native_builtin(v, "nil"))
            }
            "Binary" => {
                matches!(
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
                        | "&"
                        | "|"
                        | "~"
                        | "&~"
                        | "<<"
                        | ">>"
                ) && ["left", "right"]
                    .into_iter()
                    .all(|k| child(k).is_some_and(|v| self.expr(v, depth + 1)))
            }
            "Call" => {
                let Some(callee) = child("callee") else { return false };
                let args = s.group(at.node, "args");
                let valid = self.numeric(callee) && args.len() == 1
                    || super::direct_name(self.r, callee)
                        && self
                            .r
                            .symbol(callee)
                            .and_then(|i| self.procedures.get(&self.r.symbols[i].reference))
                            .is_some_and(|p| self.pure_scalar_call(*p, args.len()));
                valid && args.iter().all(|node| self.expr(Ref { node: *node, ..at }, depth + 1))
            }
            _ => false,
        }
    }
    fn stmt(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |key| s.role(at.node, key).map(|node| Ref { node, ..at });
        match n.kind.as_str() {
            "Block" | "For" | "Range" | "If" => {
                let mark = self.declared.len();
                let verified = match n.kind.as_str() {
                    "Block" => n
                        .children
                        .iter()
                        .all(|node| self.stmt(Ref { node: *node, ..at }, depth + 1)),
                    "Range" => {
                        let names = s.group(at.node, "names");
                        let range = child("expr");
                        n.op.is_empty()
                            && names.len() == 1
                            && s.node(names[0]).kind == "Ident"
                            && ["init", "index_type", "value_type"].iter().all(|k| child(k).is_none())
                            && range.is_some_and(|range| {
                                s.node(range.node).kind == "Binary"
                                    && matches!(s.node(range.node).op.as_str(), "..<" | "..=")
                                    && ["left", "right"].iter().all(|k| {
                                        s.role(range.node, k)
                                            .is_some_and(|node| self.expr(Ref { node, ..at }, depth + 1))
                                    })
                            })
                            && self.bind(s.text(names[0]), Local::Scalar)
                            && child("body").is_some_and(|v| self.scoped_stmt(v, depth + 1))
                    }
                    _ => {
                        child("init").is_none_or(|v| self.stmt(v, depth + 1))
                            && child("cond").is_none_or(|v| self.expr(v, depth + 1))
                            && child("body").is_some_and(|v| self.scoped_stmt(v, depth + 1))
                            && child("else").is_none_or(|v| self.scoped_stmt(v, depth + 1))
                            && child("post").is_none_or(|v| self.stmt(v, depth + 1))
                    }
                };
                self.restore(mark);
                verified
            }
            "Declaration" => {
                let names = s.group(at.node, "names");
                let values = s.group(at.node, "values");
                if names.is_empty()
                    || !crate::scoped::names(s, at.node).is_empty()
                    || !s.group(at.node, "attributes").is_empty()
                    || names.iter().any(|id| s.node(*id).kind != "Ident")
                {
                    return false;
                }
                if let ([count, error], [call]) = (names, values) {
                    if child("type").is_none() && self.stdin_read(Ref { node: *call, ..at }, depth + 1) {
                        return self.bind(s.text(*count), Local::Scalar) && self.bind(s.text(*error), Local::ReadError);
                    }
                }
                if let [name] = names {
                    if values.is_empty()
                        && child("type").is_some_and(|t| {
                            s.node(t.node).kind == "ArrayType"
                                && s.node(t.node).op.is_empty()
                                && s.role(t.node, "len")
                                    .is_some_and(|id| s.node(id).kind == "Literal" && s.text(id).parse::<u16>().is_ok())
                                && s.role(t.node, "elem").is_some_and(|node| {
                                    self.r.native_builtin(Ref { node, ..at }, "byte")
                                        || self.r.native_builtin(Ref { node, ..at }, "u8")
                                })
                        })
                    {
                        return self.bind(s.text(*name), Local::Buffer);
                    }
                    if child("type").is_none() && matches!(values,[id] if self.text_value(Ref{node:*id,..at},depth+1)) {
                        return self.bind(s.text(*name), Local::Text);
                    }
                }
                child("type").is_none_or(|v| self.numeric(v))
                    && (values.is_empty() && child("type").is_some()
                        || names.len() == values.len()
                            && values
                                .iter()
                                .all(|node| self.expr(Ref { node: *node, ..at }, depth + 1)))
                    && names
                        .iter()
                        .all(|id| s.node(*id).kind == "Ident" && self.bind(s.text(*id), Local::Scalar))
            }
            "Assignment" => {
                matches!(n.op.as_str(), "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=")
                    && s.group(at.node, "lhs").iter().all(|id| {
                        s.node(*id).kind == "Ident"
                            && (self.local(Ref { node: *id, ..at }, Local::Scalar) || s.text(*id) == "_")
                    })
                    && s.group(at.node, "rhs")
                        .iter()
                        .all(|node| self.expr(Ref { node: *node, ..at }, depth + 1))
            }
            "ExpressionStatement" => child("expr").is_some_and(|v| {
                if s.node(v.node).kind == "Call"
                    && s.role(v.node, "callee")
                        .is_some_and(|node| startup::output(self.r, Ref { node, ..at }).is_some())
                {
                    return s.group(v.node, "args").iter().all(|id| {
                        self.text_value(Ref { node: *id, ..at }, depth + 1)
                            || self.local(Ref { node: *id, ..at }, Local::ReadError)
                            || self.expr(Ref { node: *id, ..at }, depth + 1)
                    });
                }
                self.expr(v, depth + 1)
            }),
            "Return" => s.group(at.node, "values").is_empty(),
            _ => false,
        }
    }
}
