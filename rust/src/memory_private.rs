//! A closed worker has no ambient writable storage. Derive local effects by
//! induction over expressions and check each reached helper once. Inline
//! records (including fixed-capacity arrays) carry no alias. Addresses and
//! views stay in the call tree. Map headers are never ordinary values.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Access {
    Value,
    Pointer,
    View,
    Map,
    ReadMap,
    Void,
}
use Access::*;

#[derive(Default)]
pub(super) struct Summaries {
    // Recursion cannot establish its own postcondition.
    checked: HashMap<Ref, Option<Signature>>,
    // Diagnostics only. The outer contract proof can stop on an inline
    // result type before it even reaches a failed partition callback.
    failure: Option<(Ref, &'static str)>,
    pub(super) callback_failure: Option<(Ref, &'static str)>,
}
#[derive(Clone)]
struct Signature {
    params: Vec<Access>,
    needed: usize,
    result: Access,
    closed_partition: bool,
}
#[derive(Default)]
struct Frame {
    bindings: HashMap<Ref, Access>,
    result_view: Option<Ref>,
    partitions: Vec<Ref>,
}
impl Check<'_, '_> {
    // The caller contributes no storage capability. Each action gets only
    // the runtime's disjoint subview and finishes before the owner resumes.
    pub(super) fn closed_partition(&mut self, target: Ref, depth: usize) -> bool {
        self.isolated_signature(target, depth).is_some_and(|sig| {
            sig.closed_partition
        })
    }
    pub(super) fn isolated_call(&mut self, target: Ref, inputs: &[Access], depth: usize) -> bool {
        self.isolated_signature(target, depth)
            .is_some_and(|sig| sig.params == inputs && sig.result == Void)
    }
    fn private_binding(&self, at: Ref) -> Option<Ref> {
        let sym = &self.r.symbols[self.r.symbol(at)?];
        Some(Ref {
            file: sym.reference.file,
            node: sym.name_node,
        })
    }
    fn isolated_signature(&mut self, target: Ref, depth: usize) -> Option<Signature> {
        if !self.step(target, depth) {
            return None;
        }
        if let Some(known) = self.private.checked.get(&target) {
            return known.clone();
        }
        self.private.checked.insert(target, None);
        let s = &self.r.sources[target.file];
        let r = |node| Ref { node, ..target };
        if s.node(target.node).kind != "Procedure"
            || procedure_directive(s.text(target.node))
            || s.node(target.node)
                .parent
                .is_some_and(|decl| !plain_local_attributes(s, decl))
        {
            return None;
        }
        let typ = s.role(target.node, "type")?;
        let body = r(s.role(target.node, "body")?);
        let mut frame = Frame::default();
        let mut sig = Signature {
            params: Vec::new(),
            needed: 0,
            result: Void,
            closed_partition: false,
        };
        for role in ["params", "results"] {
            let Some(list) = s.role(typ, role) else {
                continue;
            };
            for &field in s.node(list).children.iter() {
                if !self.step(r(field), depth + 1)
                    || s.node(field).kind != "Field"
                    || !s.group(field, "attributes").is_empty()
                    || s.node(field).data["using_field"] == true
                    || s.node(field).data["variadic"] == true
                {
                    return None;
                }
                let default = s.role(field, "default");
                if default.is_some_and(|v| !self.shapes.literal(r(v), depth + 1)) {
                    return None;
                }
                let mode = if let Some(t) = s.role(field, "type") {
                    if self.shapes.plain(r(t), depth + 1) {
                        Value
                    } else if s.node(t).kind == "ArrayType"
                        && s.node(t).op.is_empty()
                        && s.role(t, "len").is_none()
                        && self.shapes.plain(r(s.role(t, "elem")?), depth + 1)
                    {
                        View
                    } else if s.node(t).kind == "PointerType" {
                        let elem = r(s.role(t, "elem")?);
                        if self.shapes.plain(elem, depth + 1) {
                            Pointer
                        } else {
                            self.inline_map(elem, depth + 1)?;
                            Map
                        }
                    } else {
                        self.inline_map(r(t), depth + 1)?;
                        ReadMap
                    }
                } else {
                    default?;
                    Value
                };
                if mode != Value && default.is_some() {
                    return None;
                }
                let names = s.group(field, "names");
                if role == "results" {
                    if mode == View
                        && sig.result == Void
                        && s.node(list).children.len() == 1
                        && names.iter().all(|&n| s.names.get(s.node(n).name) == "_")
                    {
                        // Every return must project directly from a borrowed
                        // input. No stack view or rebound local can escape.
                        let mut sources = frame.bindings.iter().filter(|(_, m)| **m == View);
                        frame.result_view = Some(*sources.next()?.0);
                        if sources.next().is_some() {
                            return None;
                        }
                    } else if mode != Value {
                        return None;
                    }
                    sig.result = mode;
                } else if names.is_empty() {
                    return None;
                }
                for &name in names {
                    if s.node(name).kind != "Ident" {
                        return None;
                    }
                    if role == "params" {
                        sig.params.push(mode);
                        if default.is_none() {
                            sig.needed = sig.params.len()
                        }
                    }
                    if s.names.get(s.node(name).name) != "_" {
                        frame.bindings.insert(r(name), mode);
                    }
                }
            }
        }
        self.private_node(body, &mut frame, depth + 1)?;
        // Only a completed, value-in/value-out proof is independent of
        // every caller. A borrowed input still needs each call edge checked.
        sig.closed_partition = !frame.partitions.is_empty()
            && sig.params.iter().all(|&p| p == Value)
            && matches!(sig.result, Void | Value);
        if sig.closed_partition {
            self.coverage.closed_partitions.extend(frame.partitions);
        }
        self.private.checked.insert(target, Some(sig.clone()));
        self.coverage.checked(target);
        Some(sig)
    }
    fn private_node(&mut self, at: Ref, f: &mut Frame, depth: usize) -> Option<Access> {
        if !self.step(at, depth) {
            return None;
        }
        let result = self.private_inner(at, f, depth);
        if result.is_none() {
            let reason = "Cannot prove that this worker operation uses only private values or nonescaping borrows of its assigned storage. Pass state through the assigned slice and finish using it before returning.";
            self.private.failure.get_or_insert((at, reason));
            self.note(at, reason);
        }
        result
    }
    // Taking an address (including a slice) requires a stable root. A
    // lookup copies an inline map value, but its bucket can relocate on
    // insertion. A global constant may be read, never used as scratch.
    fn stable_root(&mut self, mut at: Ref, f: &Frame, mut depth: usize) -> bool {
        loop {
            if !self.step(at, depth) {
                return false;
            }
            let s = &self.r.sources[at.file];
            match s.node(at.node).kind.as_str() {
                "Ident" => {
                    return matches!(
                        self.private_binding(at).and_then(|id| f.bindings.get(&id)),
                        Some(Value | Pointer | View)
                    )
                }
                "Index" | "Slice" | "Deref" | "Paren" | "Selector" => {
                    let Some(node) = s.role(at.node, "expr") else {
                        return false;
                    };
                    at.node = node;
                    depth += 1;
                }
                _ => return false,
            }
        }
    }
    fn private_inner(&mut self, at: Ref, f: &mut Frame, depth: usize) -> Option<Access> {
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let r = |node| Ref { node, ..at };
        let role = |key| s.role(at.node, key);
        let list = |key| s.group(at.node, key);
        let visit = |this: &mut Self, f: &mut Frame, node| this.private_node(r(node), f, depth + 1);
        let require = |this: &mut Self, f: &mut Frame, node, mode| {
            (visit(this, f, node)? == mode).then_some(())
        };
        match n.kind.as_str() {
            "Ident" => {
                if let Some(mode) = self.private_binding(at).and_then(|v| f.bindings.get(&v)) {
                    return Some(*mode);
                }
                (self.r.native_builtin(at, "nil")
                    || self.shapes.literal(at, depth + 1)
                    || self.shapes.plain(at, depth + 1))
                .then_some(Value)
            }
            "Literal" => matches!(n.op.as_str(), "integer" | "float" | "rune").then_some(Value),
            "ImplicitSelector" => Some(Value),
            "Paren" => visit(self, f, role("expr")?),
            "Deref" => {
                require(self, f, role("expr")?, Pointer)?;
                Some(Value)
            }
            "Unary" => {
                require(self, f, role("expr")?, Value)?;
                match n.op.as_str() {
                    "&" if self.stable_root(r(role("expr")?), f, depth + 1) => Some(Pointer),
                    "+" | "-" | "!" | "~" => Some(Value),
                    _ => None,
                }
            }
            "Selector" => {
                matches!(visit(self, f, role("expr")?)?, Value | Pointer).then_some(Value)
            }
            "Binary" | "Ternary" if n.op != "++" => {
                for &id in n.children.iter() {
                    require(self, f, id, Value)?;
                }
                Some(Value)
            }
            "Index" | "Slice" => {
                let base = visit(self, f, role("expr")?)?;
                if n.kind == "Index" {
                    require(self, f, role("index")?, Value)?;
                    return matches!(base, Value | View | Pointer | ReadMap | Map).then_some(Value);
                }
                if !self.stable_root(r(role("expr")?), f, depth + 1) {
                    return None;
                }
                for k in ["low", "high", "max"] {
                    if let Some(id) = role(k) {
                        require(self, f, id, Value)?;
                    }
                }
                matches!(base, Value | View | Pointer).then_some(View)
            }
            "Compound" => {
                if role("type").is_some_and(|t| !self.shapes.plain(r(t), depth + 1)) {
                    return None;
                }
                for &id in list("elems") {
                    if s.node(id).kind == "FieldValue" {
                        if s.node(s.role(id, "field")?).kind != "Ident" {
                            return None;
                        }
                        require(self, f, s.role(id, "value")?, Value)?;
                    } else {
                        require(self, f, id, Value)?;
                    }
                }
                Some(Value)
            }
            "Call" => {
                let callee = r(role("callee")?);
                let args = list("args");
                let name = s.text(callee.node);
                let builtin = |key| self.r.native_builtin(callee, key);
                if builtin("delete") {
                    self.private.failure.get_or_insert((at,
                        "A partition worker borrows its slice. It cannot delete the storage. Keep cleanup in the owner after partition returns."));
                    return None;
                }
                if builtin("assert") {
                    let [cond, messages @ ..] = args else {
                        return None;
                    };
                    require(self, f, *cond, Value)?;
                    return messages
                        .iter()
                        .all(|&m| s.node(m).kind == "Literal" && s.node(m).op == "string")
                        .then_some(Void);
                }
                if s.thor && args.len() == 3 && s.node(callee.node).kind == "Selector"
                    && name.ends_with("partition")
                    && crate::evaluation::library_member(self.r, callee, "thor:workers").as_deref() == Some("partition")
                {
                    require(self, f, args[0], View)?;
                    require(self, f, args[1], Value)?;
                    let action = self.private_target(r(args[2]))?;
                    if !self.isolated_call(action, &[View], depth + 1) {
                        self.private.callback_failure = self.private.failure.or(Some((r(args[2]),
                            "Use a partition callback accepting one borrowed slice and returning no result. Keep the slice local to the callback.")));
                        return None;
                    }
                    f.partitions.push(at);
                    self.uses_runtime = true;
                    self.coverage.checked(at);
                    return Some(Void);
                }
                if s.node(callee.node).kind == "Selector"
                    && args.len() == 2
                    && self.r.library_member(callee, "core:slice").as_deref() == Some("sort_by")
                {
                    require(self, f, args[0], View)?;
                    let proc = self.private_target(r(args[1]))?;
                    let sig = self.isolated_signature(proc, depth + 1)?;
                    return (sig.params == [Value, Value] && sig.result == Value).then_some(Void);
                }
                let mut inputs = Vec::with_capacity(args.len());
                for &id in args {
                    inputs.push(visit(self, f, id)?);
                }
                if builtin(name) {
                    match (name, inputs.as_slice()) {
                        ("len" | "cap", [Value | Pointer | View | ReadMap | Map]) => {
                            return Some(Value)
                        }
                        ("pop", [Pointer]) => return Some(Value),
                        ("clear", [Pointer])
                        | ("resize" | "ordered_remove", [Pointer, Value])
                        | ("remove_range", [Pointer, Value, Value])
                        | ("copy", [View, View]) => return Some(Void),
                        ("append", [Pointer, Value | View]) => return Some(Void),
                        ("min" | "max", v) if v.iter().all(|&m| m == Value) => return Some(Value),
                        _ => {}
                    }
                }
                if inputs == [Value] && values::number(self.r, callee) {
                    return Some(Value);
                }
                if inputs == [View]
                    && self.r.library_member(callee, "core:math/rand").as_deref() == Some("shuffle")
                {
                    return Some(Void);
                }
                let target = self.private_target(callee)?;
                let sig = self.isolated_signature(target, depth + 1)?;
                (inputs.len() >= sig.needed && sig.params.starts_with(&inputs))
                    .then_some(sig.result)
            }
            "Declaration" => {
                if !plain_local_attributes(s, at.node)
                    || !crate::scoped::names(s, at.node).is_empty()
                    || role("type").is_some_and(|t| !self.shapes.plain(r(t), depth + 1))
                {
                    return None;
                }
                let names = list("names");
                let vals = list("values");
                if let [v] = vals {
                    if s.node(*v).kind == "Procedure" && !n.mutable && !n.immutable {
                        return Some(Void);
                    }
                }
                let mut kind = Value;
                for &v in vals {
                    match visit(self, f, v)? {
                        View if names.len() == 1 && vals.len() == 1 => kind = View,
                        Value => {}
                        _ => return None,
                    }
                }
                if vals.is_empty() && role("type").is_none() {
                    return None;
                }
                for &v in names {
                    if s.node(v).kind != "Ident" {
                        return None;
                    }
                    f.bindings.insert(r(v), kind);
                }
                Some(Void)
            }
            "Assignment" => {
                for &v in list("rhs") {
                    require(self, f, v, Value)?;
                }
                for &v in list("lhs") {
                    // An insertion may invalidate bucket addresses. Accept
                    // only a single, direct store via the exclusive grant.
                    // A parenthesized read-only table is still read-only.
                    let insert = s.node(v).kind == "Index"
                        && s.role(v, "expr").is_some_and(|base| {
                            s.node(base).kind == "Ident"
                                && self
                                    .private_binding(r(base))
                                    .and_then(|id| f.bindings.get(&id))
                                    == Some(&Map)
                        });
                    if insert {
                        if list("lhs").len() != 1 || n.op != "=" {
                            return None;
                        }
                    } else if !self.stable_root(r(v), f, depth + 1) {
                        return None;
                    }
                    require(self, f, v, Value)?;
                }
                Some(Void)
            }
            "Return" => {
                if let Some(input) = f.result_view {
                    let [v] = list("values") else { return None };
                    let base = s.role(*v, "expr")?;
                    if s.node(*v).kind != "Slice"
                        || s.node(base).kind != "Ident"
                        || self.private_binding(r(base))? != input
                    {
                        return None;
                    }
                    require(self, f, *v, View)?;
                } else {
                    for &v in list("values") {
                        require(self, f, v, Value)?;
                    }
                }
                Some(Void)
            }
            "Block" => {
                for &v in n.children.iter() {
                    require(self, f, v, Void)?;
                }
                Some(Void)
            }
            "ExpressionStatement" => {
                visit(self, f, role("expr")?)?;
                Some(Void)
            }
            "Range" | "TypeSwitch" => {
                if role("init").is_some()
                    || role("value_type").is_some()
                    || role("index_type").is_some()
                {
                    return None;
                }
                let source = visit(self, f, role("expr")?)?;
                if !matches!(source, Value | ReadMap | View) {
                    return None;
                }
                for &v in list("names") {
                    f.bindings.insert(r(v), Value);
                    let v = if source != ReadMap
                        && s.node(v).kind == "Unary"
                        && s.node(v).op == "&"
                        && n.kind == "Range"
                    {
                        s.role(v, "expr")?
                    } else {
                        v
                    };
                    if s.node(v).kind != "Ident" {
                        return None;
                    }
                    f.bindings.insert(r(v), Value);
                }
                require(self, f, role("body")?, Void)?;
                Some(Void)
            }
            "If" | "For" | "Switch" | "Case" => {
                for &v in n.children.iter() {
                    if !matches!(visit(self, f, v)?, Value | Void) {
                        return None;
                    }
                }
                Some(Void)
            }
            "Other"
                if comment_group(s, at.node) || matches!(s.text(at.node), "break" | "continue") =>
            {
                Some(Void)
            }
            _ => None,
        }
    }
    fn private_target(&self, callee: Ref) -> Option<Ref> {
        let s = &self.r.sources[callee.file];
        if s.node(callee.node).kind != "Ident" {
            return None;
        }
        let p = values::constant(self.r, callee)?;
        (self.r.sources[p.file].node(p.node).kind == "Procedure").then_some(p)
    }
}
