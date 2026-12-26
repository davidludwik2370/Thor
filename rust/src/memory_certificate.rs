//! Untrusted, opt-in proof input. Use resolver identities and typed AST roles,
//! independently of the Python source reader's lexical slots. A candidate is
//! never itself evidence for a verdict or for suppressing a lint.
use super::*;
use crate::ast::Source;

#[derive(Default)]
struct Frame {
    slots: HashMap<usize, usize>,
    indices: Vec<usize>,
    maps: Vec<usize>,
    result: Option<usize>,
    helper: bool,
}

struct Emit<'a, 's> {
    r: &'a Resolver<'s>,
    file: usize,
    procedures: HashMap<usize, NodeId>,
    calls: usize,
    fuel: usize,
}

fn seq(first: String, rest: String) -> String {
    if rest == "done" {
        first
    } else {
        format!("(seq {first} {rest})")
    }
}
fn one(a: &[NodeId]) -> Option<NodeId> {
    match a {
        [n] => Some(*n),
        _ => None,
    }
}
fn number(s: &Source, n: NodeId) -> Option<u32> {
    if s.node(n).kind != "Literal" {
        return None;
    }
    s.text(n).parse().ok()
}

pub(super) fn emit(
    r: &Resolver<'_>,
    main: Ref,
    evidence: [bool; 4],
    proofs: Option<&crate::fnsafety::Proofs>,
) -> Option<Json> {
    let mut e = Emit {
        r,
        file: main.file,
        procedures: HashMap::new(),
        calls: 0,
        fuel: 16384,
    };
    let s = &r.sources[main.file];
    if !s.thor || s.nodes.len() > 1024 || !s.raw.is_ascii() {
        return None;
    }
    let mut functions = Vec::new();
    let mut resolutions = Vec::new();
    for &decl in s.node(NodeId(0)).children.iter() {
        let p = one(s.group(decl, "values"))?;
        let name = one(s.group(decl, "names"))?;
        if s.node(p).kind == "ProcedureType" {
            // A type alias has no executable body or proof of its own.
            continue;
        }
        if s.node(p).kind != "Procedure" {
            return None;
        }
        let at = Ref {
            file: main.file,
            node: p,
        };
        if s.node(p).data["pure"] == true {
            if let Some(instances) = proofs.and_then(|f| f.instances.get(&at)) {
                let span = s.node(p).span;
                // Share source binding offsets across specializations. These
                // refer to original bytes, not IDs from a different parse.
                let body = s.role(p, "body")?;
                let mut uses = Vec::new();
                for n in s.descendants(body) {
                    let id = s.node(n);
                    if id.kind != "Ident" || s.text(n) == "_" {
                        continue;
                    }
                    if let Some(symbol) = e.symbol(n) {
                        let decl = &r.symbols[symbol];
                        if decl.reference.file != main.file {
                            return None;
                        }
                        if decl.name_node != n {
                            uses.push((id.span.start, s.node(decl.name_node).span.start));
                        }
                    }
                }
                uses.sort_unstable();
                resolutions.push(json!({"start":span.start, "uses":uses}));
                for bindings in instances {
                    // Preserve the complete substitution. In particular an
                    // unsupported binding must never become a generic wildcard
                    // or match the identity of a monomorphic procedure.
                    let mut identity =
                        json!({"name":s.text(name),"start":span.start,"end":span.end});
                    if !bindings.is_empty() {
                        let Some(types) = bindings
                            .iter()
                            .map(|(key, ty)| match ty {
                                crate::semantics::Type::Scalar {
                                    name,
                                    untyped: false,
                                } if matches!(name.as_str(), "int" | "u8") => {
                                    Some((key.clone(), Json::String(name.as_str().to_owned())))
                                }
                                _ => None,
                            })
                            .collect::<Option<serde_json::Map<String, Json>>>()
                        else {
                            continue;
                        };
                        identity["types"] = Json::Object(types);
                    }
                    functions.push(identity);
                }
            }
        }
        e.procedures.insert(e.symbol(name)?, p);
    }
    // A checked function can have a certificate even when the calling
    // program is outside the structured buffer subset.
    let code = e.block(s.role(main.node, "body")?, &mut Frame::default(), 0);
    Some(
        json!({"version":1,"sha256":crate::digest::sha256(s.raw.as_bytes()),
        "code":code, "decision":evidence, "checked_functions":functions,
        "function_bindings":resolutions}),
    )
}

impl Emit<'_, '_> {
    fn symbol(&self, node: NodeId) -> Option<usize> {
        self.r.symbol(Ref {
            file: self.file,
            node,
        })
    }
    fn slot(&self, f: &Frame, n: NodeId) -> Option<usize> {
        if self.r.sources[self.file].node(n).kind != "Ident" {
            return None;
        }
        f.slots.get(&self.symbol(n)?).copied()
    }
    // A loop can abstract the trip count, but not arbitrary work in
    // computing it. Only a literal or a header-only length is inert.
    fn range(&self, stmt: NodeId, f: &Frame) -> Option<NodeId> {
        let s = &self.r.sources[self.file];
        let expr = s.role(stmt, "expr")?;
        if s.node(expr).kind != "Binary"
            || s.node(expr).op != "..<"
            || number(s, s.role(expr, "left")?)? != 0
        {
            return None;
        }
        let end = s.role(expr, "right")?;
        if number(s, end).is_none() {
            if s.node(end).kind != "Call"
                || !self.r.native_builtin(
                    Ref {
                        file: self.file,
                        node: s.role(end, "callee")?,
                    },
                    "len",
                )
            {
                return None;
            }
            self.slot(f, one(s.group(end, "args"))?)?;
        }
        one(s.group(stmt, "names"))
    }
    fn touch(&self, n: NodeId, f: &Frame) -> Option<String> {
        let s = &self.r.sources[self.file];
        if s.node(n).kind != "Index" {
            return None;
        }
        let x = self.slot(f, s.role(n, "expr")?)?;
        let i = s.role(n, "index")?;
        if f.maps.contains(&x) {
            // The logical map owner has one cell, independent of the key.
            number(s, i)?;
            return Some(format!("(act (.touch {x} 0))"));
        }
        if self.symbol(i).is_some_and(|id| f.indices.contains(&id)) {
            Some(format!("(indexed {x})"))
        } else {
            Some(format!("(act (.touch {x} {}))", number(s, i)?))
        }
    }
    fn deletion(&self, n: NodeId, f: &Frame) -> Option<usize> {
        let s = &self.r.sources[self.file];
        let call = s.role(n, "expr")?;
        let callee = s.role(call, "callee")?;
        if !self.r.native_builtin(
            Ref {
                file: self.file,
                node: callee,
            },
            "delete",
        ) {
            return None;
        }
        self.slot(f, one(s.group(call, "args"))?)
    }
    fn scalar_map(&self, n: NodeId) -> bool {
        let s = &self.r.sources[self.file];
        if s.node(n).kind != "Call" {
            return false;
        }
        let (Some(node), [ty]) = (s.role(n, "callee"), s.group(n, "args")) else {
            return false;
        };
        s.node(*ty).kind == "MapType"
            && s.text(*ty).split_whitespace().collect::<String>() == "map[int]int"
            && self.r.native_builtin(
                Ref {
                    file: self.file,
                    node,
                },
                "make",
            )
    }
    fn value(&mut self, n: NodeId, dst: usize, f: &Frame, depth: usize) -> Option<String> {
        let s = &self.r.sources[self.file];
        match s.node(n).kind.as_str() {
            "Ident" => Some(format!("(act (.copy {dst} {}))", self.slot(f, n)?)),
            "Slice" => {
                let src = self.slot(f, s.role(n, "expr")?)?;
                let lo = match s.role(n, "low") {
                    Some(i) => number(s, i)?,
                    None => 0,
                };
                let hi = match s.role(n, "high") {
                    Some(i) => format!("(some {})", number(s, i)?),
                    None => "none".into(),
                };
                Some(format!("(act (.slice {dst} {src} {lo} {hi}))"))
            }
            "OrPanic" => {
                let call = s.role(n, "expr")?;
                if !self.r.native_builtin(
                    Ref {
                        file: self.file,
                        node: s.role(call, "callee")?,
                    },
                    "make",
                ) {
                    return None;
                }
                let [ty, len] = s.group(call, "args") else {
                    return None;
                };
                if s.node(*ty).kind != "ArrayType"
                    || s.role(*ty, "len").is_some()
                    || !matches!(s.text(s.role(*ty, "elem")?), "int" | "u8")
                {
                    return None;
                }
                Some(format!("(act (.make {dst} {}))", number(s, *len)?))
            }
            "Call" => {
                self.calls += 1;
                if self.calls > 16 {
                    return None;
                }
                let arg = self.slot(f, one(s.group(n, "args"))?)?;
                let callee = *self.procedures.get(&self.symbol(s.role(n, "callee")?)?)?;
                let ty = s.role(callee, "type")?;
                let param = one(&s.node(s.role(ty, "params")?).children)?;
                let result = one(&s.node(s.role(ty, "results")?).children)?;
                let mut local = Frame {
                    helper: true,
                    ..Default::default()
                };
                local
                    .slots
                    .insert(self.symbol(one(s.group(param, "names"))?)?, 0);
                if let [out] = s.group(result, "names") {
                    local.slots.insert(self.symbol(*out)?, 1);
                    local.result = Some(1);
                }
                let body = self.block(s.role(callee, "body")?, &mut local, depth + 1)?;
                let op = claim::replay_call(s, s.node(callee).parent?)?;
                match op {
                    // This summary is exact only for an unchanged, whole input.
                    "transfer" if body == "(result 0)" => Some(format!("(transfer {dst} {arg})")),
                    "consume" | "transfer" => None,
                    _ => Some(format!("({op} {dst} {arg} {body})")),
                }
            }
            _ => None,
        }
    }
    // A consuming helper must release exactly its argument. Never infer
    // this from the attribute alone or silently drop extra statements.
    fn release_call(&mut self, stmt: NodeId, f: &Frame, depth: usize) -> Option<usize> {
        if let Some(slot) = self.deletion(stmt, f) {
            return Some(slot);
        }
        self.calls += 1;
        if self.calls > 16 {
            return None;
        }
        let s = &self.r.sources[self.file];
        let call = s.role(stmt, "expr")?;
        let arg = self.slot(f, one(s.group(call, "args"))?)?;
        let proc = *self
            .procedures
            .get(&self.symbol(s.role(call, "callee")?)?)?;
        if claim::replay_call(s, s.node(proc).parent?)? != "consume" {
            return None;
        }
        let ty = s.role(proc, "type")?;
        let param = one(&s.node(s.role(ty, "params")?).children)?;
        let mut local = Frame {
            helper: true,
            ..Default::default()
        };
        local
            .slots
            .insert(self.symbol(one(s.group(param, "names"))?)?, 0);
        let body = self.block(s.role(proc, "body")?, &mut local, depth + 1)?;
        matches!(body.as_str(), "(act (.free 0))" | "(unwind 0 done)").then_some(arg)
    }

    fn block(&mut self, n: NodeId, f: &mut Frame, depth: usize) -> Option<String> {
        if depth > 80 {
            return None;
        }
        let s = &self.r.sources[self.file];
        let nodes = if s.node(n).kind == "Case" {
            s.group(n, "body")
        } else if s.node(n).kind == "Block" {
            &s.node(n).children
        } else {
            return None;
        };
        let mut ops = Vec::new();
        for &stmt in nodes {
            self.fuel = self.fuel.checked_sub(1)?;
            if s.role(stmt, "init").is_some() || s.role(stmt, "label").is_some() {
                return None;
            }
            let mut scope = None;
            let mut drop = None;
            let op = match s.node(stmt).kind.as_str() {
                "Declaration" => {
                    if !s.group(stmt, "attributes").is_empty() || s.role(stmt, "type").is_some() {
                        return None;
                    }
                    let name = one(s.group(stmt, "names"))?;
                    let slot = f.slots.len();
                    let rhs = one(s.group(stmt, "values"))?;
                    let val = if self.scalar_map(rhs) && !f.helper {
                        f.maps.push(slot);
                        format!("(act (.make {slot} 1))")
                    } else {
                        self.value(rhs, slot, f, depth)?
                    };
                    if f.slots.insert(self.symbol(name)?, slot).is_some() {
                        return None;
                    }
                    scope = Some(slot);
                    if !crate::scoped::names(s, stmt).is_empty() {
                        drop = scope
                    }
                    val
                }
                "Assignment" if s.node(stmt).op == "=" => {
                    let lhs = one(s.group(stmt, "lhs"))?;
                    let rhs = one(s.group(stmt, "rhs"))?;
                    if s.text(lhs) == "_" {
                        self.touch(rhs, f)?
                    } else if s.node(lhs).kind == "Index" {
                        number(s, rhs)?;
                        self.touch(lhs, f)?
                    } else {
                        self.value(rhs, self.slot(f, lhs)?, f, depth)?
                    }
                }
                "Defer" => {
                    drop = Some(self.release_call(s.role(stmt, "stmt")?, f, depth)?);
                    String::new()
                }
                "ExpressionStatement" => {
                    format!("(act (.free {}))", self.release_call(stmt, f, depth)?)
                }
                "Return" => match s.group(stmt, "values") {
                    [] if !f.helper => "leave".into(),
                    [] => format!("(result {})", f.result?),
                    [v] if f.result.is_none() && s.node(*v).kind == "Ident" => {
                        format!("(result {})", self.slot(f, *v)?)
                    }
                    [v] => {
                        let dst = f.result.unwrap_or(f.slots.len());
                        seq(self.value(*v, dst, f, depth)?, format!("(result {dst})"))
                    }
                    _ => return None,
                },
                "Block" => self.block(stmt, f, depth + 1)?,
                "Range" => {
                    let index = self.range(stmt, f)?;
                    f.indices.push(self.symbol(index)?);
                    let body = self.block(s.role(stmt, "body")?, f, depth + 1)?;
                    f.indices.pop();
                    format!("(loop {body})")
                }
                "If" => {
                    let cond = s.role(stmt, "cond")?;
                    let a = self.block(s.role(stmt, "body")?, f, depth + 1)?;
                    let b = match s.role(stmt, "else") {
                        Some(b) => self.block(b, f, depth + 1)?,
                        None => "done".into(),
                    };
                    match s.text(cond) {
                        "true" => a,
                        "false" => b,
                        _ if s.node(cond).kind == "Binary"
                            && matches!(
                                s.node(cond).op.as_str(),
                                "==" | "!=" | "<" | ">" | "<=" | ">="
                            )
                            && number(s, s.role(cond, "right")?).is_some() =>
                        {
                            seq(
                                self.touch(s.role(cond, "left")?, f)?,
                                format!("(fork {a} {b})"),
                            )
                        }
                        _ => return None,
                    }
                }
                "Switch" => {
                    let read = self.touch(s.role(stmt, "expr")?, f)?;
                    let mut arms = vec![];
                    let mut rest = "done".to_owned();
                    let mut default_seen = false;
                    for &arm in s.node(s.role(stmt, "body")?).children.iter() {
                        if s.node(arm).kind != "Case"
                            || s.group(arm, "types")
                                .iter()
                                .any(|&label| number(s, label).is_none())
                        {
                            return None;
                        }
                        let item = self.block(arm, f, depth + 1)?;
                        if s.group(arm, "types").is_empty() {
                            if default_seen {
                                return None;
                            }
                            default_seen = true;
                            rest = item
                        } else {
                            arms.push(item)
                        }
                    }
                    for item in arms.into_iter().rev() {
                        rest = format!("(fork {item} {rest})")
                    }
                    seq(read, rest)
                }
                _ => return None,
            };
            ops.push((scope, drop, op));
        }
        let mut code = "done".to_owned();
        for (scope, drop, op) in ops.into_iter().rev() {
            if let Some(x) = drop {
                code = format!("(unwind {x} {code})")
            }
            if !op.is_empty() {
                code = seq(op, code)
            }
            if let Some(x) = scope {
                code = format!("(scope {x} {code})")
            }
        }
        Some(code)
    }
}
