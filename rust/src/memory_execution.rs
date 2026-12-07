//! Bounded source interpreter for the closed executable proof. An unhandled
//! node ends the proof at its source position; no default expression is safe.
use super::*;
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
enum Value {
    Int(i32),
    Bool(bool),
    UnknownInt,
    UnknownBool,
    Text,
    Arguments,
    Slice { id: usize, start: usize, len: usize },
    Unit,
}
struct Allocation {
    len: usize,
    freed: bool,
    entries: BTreeMap<usize, i32>,
}
type Frame = HashMap<String, Value>;
pub(super) enum Stop {
    Branch,
    Trap,
    Gap(Event),
    Violation(Event),
}
type Result<T> = std::result::Result<T, Stop>;
pub(super) struct Execution<'a, 's> {
    r: &'a Resolver<'s>,
    procedures: &'a HashMap<Ref, Ref>,
    allocations: Vec<Allocation>,
    calls: HashSet<Ref>,
    decisions: std::vec::IntoIter<bool>,
    steps: usize,
    assertions: bool,
    pub(super) feasibility_gap: Option<Event>,
    pub(super) trace: Vec<Event>,
}

impl<'a, 's> Execution<'a, 's> {
    pub(super) fn new(
        r: &'a Resolver<'s>,
        procedures: &'a HashMap<Ref, Ref>,
        flags: &[String],
        decisions: Vec<bool>,
    ) -> Self {
        Self {
            r,
            procedures,
            decisions: decisions.into_iter(),
            allocations: vec![],
            calls: HashSet::new(),
            steps: 0,
            assertions: !flags.iter().any(|f| f == "-disable-assert"),
            feasibility_gap: None,
            trace: vec![],
        }
    }
    fn s(&self, a: Ref) -> &crate::ast::Source {
        &self.r.sources[a.file]
    }
    fn kind(&self, a: Ref) -> &str {
        self.s(a).node(a.node).kind.as_str()
    }
    fn text(&self, a: Ref) -> &str {
        self.s(a).text(a.node)
    }
    fn role(&self, a: Ref, key: &str) -> Option<Ref> {
        self.s(a).role(a.node, key).map(|node| Ref { node, ..a })
    }
    fn field(&self, a: Ref, key: &str) -> Result<Ref> {
        self.role(a, key)
            .ok_or_else(|| self.gap(a, format!("Missing {key} in {}.", self.kind(a))))
    }
    fn list(&self, a: Ref, key: &str) -> Vec<Ref> {
        self.s(a)
            .group(a.node, key)
            .iter()
            .map(|node| Ref { node: *node, ..a })
            .collect()
    }
    fn gap(&self, a: Ref, message: impl Into<String>) -> Stop {
        Stop::Gap(Event::at(self.r, a, message))
    }
    fn record(&mut self, a: Ref, message: impl Into<String>) {
        // Stop before dropping any part of an unsafe witness.
        self.trace.push(Event::at(self.r, a, message));
    }
    fn step(&mut self, a: Ref, depth: usize) -> Result<()> {
        self.steps += 1;
        if depth > 80 || self.steps > 16_384 {
            return Err(self.gap(
                a,
                "Execution proof limit reached before the remaining statements and cleanups could be checked.",
            ));
        }
        Ok(())
    }
    pub(super) fn main(&mut self, main: Ref) -> Result<()> {
        self.record(main, "Enter main on the initial thread.");
        self.procedure(main, &[], 0).map(|_| ())
    }
    fn procedure(&mut self, proc: Ref, args: &[Value], depth: usize) -> Result<Value> {
        self.step(proc, depth)?;
        if !self.calls.insert(proc) {
            return Err(self.gap(
                proc,
                "Recursive calls need a summary covering every invocation's inputs, releases and results.",
            ));
        }
        let signature = self.field(proc, "type")?;
        let s = &self.r.sources[proc.file];
        let params = self.field(signature, "params")?;
        let mut frame = Frame::new();
        let mut supplied = args.iter();
        for &field in s.node(params.node).children.iter() {
            let f = Ref { node: field, ..proc };
            let annotation = self.field(f, "type")?;
            if self.kind(f) != "Field"
                || self.role(f, "default").is_some()
                || !s.group(field, "attributes").is_empty()
                || has_directive(self.text(f), &[])
                || !matches!(self.text(annotation), "int" | "bool" | "[]int")
            {
                return Err(self.gap(
                    f,
                    "Parameter type, directive or default requires a calling and storage contract outside this proof.",
                ));
            }
            for n in self.list(f, "names") {
                let val = *supplied
                    .next()
                    .ok_or_else(|| self.gap(f, "Missing a proven argument binding."))?;
                frame.insert(self.text(n).into(), val);
            }
        }
        if supplied.next().is_some() {
            return Err(self.gap(proc, "Could not match the concrete arguments to this procedure."));
        }
        if let Some(results) = self.role(signature, "results") {
            for &field in s.node(results.node).children.iter() {
                if !s.group(field, "names").is_empty()
                    || !s
                        .role(field, "type")
                        .is_some_and(|t| matches!(s.text(t), "int" | "bool" | "[]int"))
                {
                    return Err(self.gap(
                        Ref { node: field, ..proc },
                        "Named or aggregate result storage requires a separate proof.",
                    ));
                }
            }
        }
        if s.node(proc.node).data["pure"] == true {
            // Only flat live inputs and scalar results cross this summary. A
            // checked fn may trap, so paths after it need independent evidence
            // of feasibility before a concrete violation can be claimed.
            let result = self.field(signature, "results")?;
            let fields = &s.node(result.node).children;
            if fields.len() != 1 {
                return Err(self.gap(
                    proc,
                    "The checked function's result ownership graph is outside this caller proof.",
                ));
            }
            let typ = self.field(
                Ref {
                    node: fields[0],
                    ..proc
                },
                "type",
            )?;
            let value = match self.text(typ) {
                "int" => Value::UnknownInt,
                "bool" => Value::UnknownBool,
                _ => return Err(self.gap(
                    typ,
                    "The checked function returns an owner; its result extent and alias graph require a caller proof.",
                )),
            };
            self.feasibility_gap.get_or_insert_with(|| {
                Event::at(
                    self.r,
                    proc,
                    "This checked fn establishes safe memory effects. Its return value and whether it returns on this path are unproved.",
                )
            });
            self.calls.remove(&proc);
            return Ok(value);
        }
        let body = self.field(proc, "body")?;
        if has_directive(self.text(proc), &[]) {
            return Err(self.gap(
                proc,
                "A directive in this procedure can change evaluation or checks. Its lowering is outside the execution proof.",
            ));
        }
        let result = self.block(body, &mut frame, depth + 1)?.unwrap_or(Value::Unit);
        self.calls.remove(&proc);
        Ok(result)
    }
    fn block(&mut self, at: Ref, frame: &mut Frame, depth: usize) -> Result<Option<Value>> {
        self.step(at, depth)?;
        if self.kind(at) != "Block" {
            return Err(self.gap(at, "Cannot establish the scope of cleanup for this statement."));
        }
        let mut pending = Vec::new();
        let mut locals = Vec::new();
        let mut returned = None;
        for &node in self.r.sources[at.file].node(at.node).children.iter() {
            let a = Ref { node, ..at };
            self.step(a, depth)?;
            match self.kind(a) {
                "Block" => returned = self.block(a, frame, depth + 1)?,
                "Declaration" => {
                    let names = self.list(a, "names");
                    let expr = self.list(a, "values");
                    if names.len() != 1
                        || expr.len() != 1
                        || self.role(a, "type").is_some()
                        || !self.list(a, "attributes").is_empty()
                        || !self.s(a).node(a.node).mutable && !self.s(a).node(a.node).immutable
                    {
                        return Err(self.gap(
                            a,
                            "The declaration needs a storage, type conversion or initialization rule outside this proof.",
                        ));
                    }
                    let name = self.text(names[0]).to_owned();
                    if frame.contains_key(&name) {
                        return Err(self.gap(a, "A shadowing declaration needs a distinct storage binding."));
                    }
                    let value = self.expr(expr[0], frame, depth + 1)?;
                    if let Value::Slice { id, .. } = value {
                        self.record(names[0], format!("Bind '{name}' to allocation {}.", id + 1));
                    }
                    frame.insert(name.clone(), value);
                    locals.push(name.clone());
                    if !crate::scoped::names(self.s(a), a.node).is_empty() {
                        pending.push((name, a, value));
                    }
                }
                "Defer" => {
                    let stmt = self.field(a, "stmt")?;
                    let call = self.field(stmt, "expr")?;
                    let callee = self.field(call, "callee")?;
                    let args = self.list(call, "args");
                    if self.kind(call) != "Call"
                        || !self.r.native_builtin(callee, "delete")
                        || args.len() != 1
                        || self.kind(args[0]) != "Ident"
                    {
                        return Err(self.gap(
                            a,
                            "Deferred effects require a proof of the saved storage and cleanup order.",
                        ));
                    }
                    let name = self.text(args[0]).to_owned();
                    let val = self.expr(args[0], frame, depth + 1)?;
                    pending.push((name, a, val));
                }
                "Return" => {
                    let values = self.list(a, "values");
                    returned = Some(match values.as_slice() {
                        [] => Value::Unit,
                        [v] => self.expr(*v, frame, depth + 1)?,
                        _ => return Err(self.gap(a, "Multiple returned owners require a transfer proof.")),
                    });
                }
                "ExpressionStatement" => {
                    self.expr(self.field(a, "expr")?, frame, depth + 1)?;
                }
                "Assignment" => {
                    let lhs = self.list(a, "lhs");
                    let rhs = self.list(a, "rhs");
                    if self.s(a).node(a.node).op != "=" || lhs.len() != 1 || rhs.len() != 1 {
                        return Err(self.gap(
                            a,
                            "Compound or parallel assignment needs an evaluation-order and alias proof.",
                        ));
                    }
                    if self.kind(lhs[0]) == "Index" {
                        if !matches!(self.kind(rhs[0]), "Ident" | "Literal") {
                            return Err(self.gap(
                                a,
                                "The indexed assignment has a computed right side; its evaluation order needs a proof.",
                            ));
                        }
                        let (id, index) = self.index(lhs[0], frame, depth + 1)?;
                        let value = self.expr(rhs[0], frame, depth + 1)?;
                        let Value::Int(n) = value else {
                            return Err(self.gap(a, "The stored element is outside the integer-slice model."));
                        };
                        self.live(a, id)?;
                        self.allocations[id].entries.insert(index, n);
                    } else if self.kind(lhs[0]) == "Ident" {
                        let value = self.expr(rhs[0], frame, depth + 1)?;
                        let name = self.text(lhs[0]);
                        if name != "_" {
                            let slot = frame.get_mut(name).ok_or_else(|| {
                                self.gap(
                                    a,
                                    "A store outside the current frame may affect global or borrowed storage.",
                                )
                            })?;
                            *slot = value;
                        }
                    } else {
                        return Err(self.gap(lhs[0], "Cannot establish which live allocation receives this store."));
                    }
                }
                "If" => {
                    if self.role(a, "init").is_some() {
                        return Err(self.gap(a, "Conditional initialization requires a separate scope proof."));
                    }
                    let cond = self.expr(self.field(a, "cond")?, frame, depth + 1)?;
                    let taken = self.condition(cond, a)?;
                    self.record(a, format!("The condition evaluates to {taken}."));
                    if let Some(arm) = self.role(a, if taken { "body" } else { "else" }) {
                        returned = self.block(arm, frame, depth + 1)?;
                    }
                }
                "Range" => {
                    let range = self.field(a, "expr")?;
                    let bindings = self.list(a, "names");
                    if !self.s(a).node(a.node).op.is_empty()
                        || self.role(a, "value_type").is_some()
                        || self.role(a, "index_type").is_some()
                        || self.kind(range) != "Binary"
                        || self.s(a).node(range.node).op != "..<"
                        || bindings.len() != 1
                        || self.role(a, "init").is_some()
                    {
                        return Err(self.gap(a, "The loop needs an invariant for the storage live at each iteration."));
                    }
                    let lo = self.integer(self.field(range, "left")?, frame, depth + 1)?;
                    let hi = self.integer(self.field(range, "right")?, frame, depth + 1)?;
                    let name = self.text(bindings[0]).to_owned();
                    if frame.contains_key(&name) {
                        return Err(self.gap(a, "The loop binding shadows tracked storage."));
                    }
                    for index in lo..hi {
                        frame.insert(name.clone(), Value::Int(index));
                        self.record(a, format!("Loop iteration {name} = {index}."));
                        returned = self.block(self.field(a, "body")?, frame, depth + 1)?;
                        if returned.is_some() {
                            break;
                        }
                    }
                    frame.remove(&name);
                }
                kind => {
                    return Err(self.gap(
                        a,
                        format!("{kind}: its control flow and effects on live storage have not been verified."),
                    ))
                }
            }
            if returned.is_some() {
                break;
            }
        }
        for (name, site, original) in pending.into_iter().rev() {
            let val = frame.get(&name).copied();
            match (original, val) {
                (
                    Value::Slice {
                        id: i,
                        start: a,
                        len: b,
                    },
                    Some(Value::Slice {
                        id: j,
                        start: c,
                        len: d,
                    }),
                ) if (i, a, b) == (j, c, d) => self.release(site, original)?,
                _ => {
                    return Err(self.gap(
                        site,
                        "A deferred owner changed before scope exit; the identity of its cleanup requires review.",
                    ))
                }
            }
        }
        for name in locals {
            frame.remove(&name);
        }
        Ok(returned)
    }
    fn live(&self, a: Ref, id: usize) -> Result<()> {
        if self.allocations[id].freed {
            Err(Stop::Violation(Event::at(
                self.r,
                a,
                format!("Use of allocation {} after its release.", id + 1),
            )))
        } else {
            Ok(())
        }
    }
    fn release(&mut self, a: Ref, value: Value) -> Result<()> {
        let Value::Slice { id, start, len } = value else {
            return Err(self.gap(a, "Cannot identify the allocation passed to cleanup."));
        };
        if self.allocations[id].len == 0 {
            return Ok(());
        }
        if self.allocations[id].freed {
            return Err(Stop::Violation(Event::at(
                self.r,
                a,
                format!("Allocation {} is released a second time.", id + 1),
            )));
        }
        if start != 0 || len != self.allocations[id].len {
            return Err(self.gap(
                a,
                "A partial view reaches delete; the allocator requires the original owning buffer.",
            ));
        }
        self.allocations[id].freed = true;
        self.record(a, format!("Release allocation {}.", id + 1));
        Ok(())
    }
    fn condition(&mut self, value: Value, a: Ref) -> Result<bool> {
        match value {
            Value::Bool(b) => Ok(b),
            Value::UnknownBool => self.decisions.next().ok_or(Stop::Branch),
            _ => Err(self.gap(a, "The branch condition has no established boolean value.")),
        }
    }
    fn integer(&mut self, a: Ref, frame: &Frame, depth: usize) -> Result<i32> {
        match self.expr(a, frame, depth)? {
            Value::Int(n) => Ok(n),
            _ => Err(self.gap(a, "The integer value needed for this path is unknown.")),
        }
    }
    fn index(&mut self, a: Ref, frame: &Frame, depth: usize) -> Result<(usize, usize)> {
        let receiver = self.field(a, "expr")?;
        let subscript = self.field(a, "index")?;
        if ![receiver, subscript]
            .iter()
            .any(|part| matches!(self.kind(*part), "Literal" | "Ident"))
        {
            return Err(self.gap(
                a,
                "The indexed receiver and subscript are both computed. Their memory effects require an evaluation-order proof.",
            ));
        }
        let val = self.expr(self.field(a, "expr")?, frame, depth + 1)?;
        let Value::Slice { id, start, len } = val else {
            return Err(self.gap(a, "The backing storage of this indexed value is unknown."));
        };
        let n = self.integer(self.field(a, "index")?, frame, depth + 1)?;
        // Thor has additional indexing syntax. Do not assume a negative Odin
        // index always traps in the lowered program.
        if n < 0 {
            return Err(self.gap(a, "A negative index requires the lowered index and bounds proof."));
        }
        if n as usize >= len {
            return Err(Stop::Trap);
        }
        self.live(a, id)?;
        Ok((id, start + n as usize))
    }
    fn expr(&mut self, a: Ref, frame: &Frame, depth: usize) -> Result<Value> {
        self.step(a, depth)?;
        match self.kind(a) {
            "Literal" if self.s(a).node(a.node).op == "integer" => {
                self.text(a).parse::<i32>().map(Value::Int).map_err(|_| {
                    self.gap(
                        a,
                        "The integer literal exceeds the supported concrete range or spelling.",
                    )
                })
            }
            "Literal" if self.s(a).node(a.node).op == "string" => Ok(Value::Text),
            "Selector" if self.r.library_member(a, "core:os").as_deref() == Some("args") => Ok(Value::Arguments),
            "Ident" => {
                if let Some(v) = frame.get(self.text(a)) {
                    return Ok(*v);
                }
                for (name, v) in [("true", true), ("false", false)] {
                    if self.r.native_builtin(a, name) {
                        return Ok(Value::Bool(v));
                    }
                }
                Err(self.gap(
                    a,
                    format!("Cannot establish the value or storage of '{}'.", self.text(a)),
                ))
            }
            "Paren" => self.expr(self.field(a, "expr")?, frame, depth + 1),
            "Binary" => {
                let lhs = self.field(a, "left")?;
                let rhs = self.field(a, "right")?;
                if !matches!(self.s(a).node(a.node).op.as_str(), "&&" | "||")
                    && ![lhs, rhs].iter().any(|t| matches!(self.kind(*t), "Ident" | "Literal"))
                {
                    return Err(self.gap(
                        a,
                        "Both operands are computed; their effects and evaluation order require an independent proof.",
                    ));
                }
                let left = self.expr(lhs, frame, depth + 1)?;
                let op = self.r.sources[a.file].node(a.node).op.as_str();
                let left = if matches!(op, "&&" | "||") {
                    Value::Bool(self.condition(left, a)?)
                } else {
                    left
                };
                if matches!((left, op), (Value::Bool(false), "&&") | (Value::Bool(true), "||")) {
                    return Ok(left);
                }
                let right = self.expr(self.field(a, "right")?, frame, depth + 1)?;
                match (left, right) {
                    (Value::Int(x), Value::Int(y)) => match op {
                        "==" => Ok(Value::Bool(x == y)),
                        "!=" => Ok(Value::Bool(x != y)),
                        "<" => Ok(Value::Bool(x < y)),
                        ">" => Ok(Value::Bool(x > y)),
                        "<=" => Ok(Value::Bool(x <= y)),
                        ">=" => Ok(Value::Bool(x >= y)),
                        _ => match op {
                            "+" => x.checked_add(y),
                            "-" => x.checked_sub(y),
                            "*" => x.checked_mul(y),
                            _ => None,
                        }
                        .map(Value::Int)
                        .ok_or_else(|| {
                            self.gap(
                                a,
                                "Arithmetic width, overflow or operator behavior is outside the concrete proof.",
                            )
                        }),
                    },
                    (Value::Bool(x), Value::Bool(y)) => match op {
                        "==" => Ok(Value::Bool(x == y)),
                        "!=" => Ok(Value::Bool(x != y)),
                        "&&" => Ok(Value::Bool(x && y)),
                        "||" => Ok(Value::Bool(x || y)),
                        _ => Err(self.gap(a, "Unsupported boolean operation.")),
                    },
                    (Value::Int(_) | Value::UnknownInt, Value::Int(_) | Value::UnknownInt)
                        if matches!(op, "==" | "!=" | "<" | ">" | "<=" | ">=") =>
                    {
                        Ok(Value::UnknownBool)
                    }
                    (Value::Bool(_) | Value::UnknownBool, Value::Bool(_) | Value::UnknownBool)
                        if matches!(op, "==" | "!=" | "&&" | "||") =>
                    {
                        Ok(Value::UnknownBool)
                    }
                    _ => Err(self.gap(a, "Cannot establish effects of this operator for its operand types.")),
                }
            }
            "Index" | "Slice"
                if self.role(a, "expr").is_some_and(|v| {
                    self.r.library_member(v, "core:os").as_deref() == Some("args")
                        || self.kind(v) == "Ident" && matches!(frame.get(self.text(v)), Some(Value::Arguments))
                }) =>
            {
                // The pinned OS package owns the live strings until finalization.
                // Each bound can trap. Do not invent an argc for a later witness.
                for key in ["index", "low", "high"] {
                    if let Some(bound) = self.role(a, key) {
                        if !matches!(self.kind(bound), "Ident" | "Literal")
                            || self.integer(bound, frame, depth + 1)? < 0
                        {
                            return Err(self.gap(
                                bound,
                                "A computed argument index needs a separate bounds and evaluation-order proof.",
                            ));
                        }
                    }
                }
                self.feasibility_gap.get_or_insert_with(|| {
                    Event::at(
                        self.r,
                        a,
                        "Continuing past the argument access depends on the process argument count.",
                    )
                });
                Ok(if self.kind(a) == "Index" {
                    Value::Text
                } else {
                    Value::Arguments
                })
            }
            "Index" => {
                let (id, n) = self.index(a, frame, depth + 1)?;
                Ok(Value::Int(*self.allocations[id].entries.get(&n).unwrap_or(&0)))
            }
            "Slice" => {
                for role in ["low", "high"] {
                    if let Some(bound) = self.role(a, role) {
                        if !matches!(self.kind(bound), "Literal" | "Ident") {
                            return Err(self.gap(
                                bound,
                                "This computed slice endpoint requires a value and evaluation-order proof.",
                            ));
                        }
                    }
                }
                let base = self.expr(self.field(a, "expr")?, frame, depth + 1)?;
                let Value::Slice { id, start, len } = base else {
                    return Err(self.gap(a, "The sliced backing allocation is unknown."));
                };
                let lo = match self.role(a, "low") {
                    Some(t) => self.integer(t, frame, depth + 1)?,
                    None => 0,
                };
                let hi = match self.role(a, "high") {
                    Some(t) => self.integer(t, frame, depth + 1)?,
                    None => len as i32,
                };
                if lo < 0 || hi < 0 || self.text(a).contains("..") {
                    return Err(self.gap(a, "The slice bounds require a separate lowering proof."));
                }
                if lo > hi || hi as usize > len {
                    return Err(Stop::Trap);
                }
                if self.allocations[id].freed {
                    return Err(self.gap(
                        a,
                        "A view is formed after cleanup; its backing can no longer be proved valid.",
                    ));
                }
                Ok(Value::Slice {
                    id,
                    start: start + lo as usize,
                    len: (hi - lo) as usize,
                })
            }
            "Call" => self.call(a, frame, depth + 1),
            kind => Err(self.gap(
                a,
                format!("{kind}: the expression's memory effects or value are outside the checked execution model."),
            )),
        }
    }
    fn call(&mut self, a: Ref, frame: &Frame, depth: usize) -> Result<Value> {
        let target = self.field(a, "callee")?;
        let args = self.list(a, "args");
        if let Some(returns_count) = super::startup::output(self.r, target) {
            if args.len() > 1 && args.iter().any(|v| !matches!(self.kind(*v), "Literal" | "Ident")) {
                return Err(self.gap(a, "Computed output arguments need an evaluation-order proof."));
            }
            for arg in args {
                match self.expr(arg, frame, depth + 1)? {
                    Value::Int(_)
                    | Value::Bool(_)
                    | Value::UnknownInt
                    | Value::UnknownBool
                    | Value::Text
                    | Value::Arguments => {}
                    Value::Slice { id, len: 0, .. } if self.allocations[id].freed => {
                        return Err(self.gap(arg, "The output view has released backing, but its length is zero. No invalid element read has been established."));
                    }
                    Value::Slice { id, .. } => self.live(arg, id)?,
                    _ => {
                        return Err(self.gap(
                            arg,
                            "This output argument needs a formatter and storage-lifetime contract.",
                        ))
                    }
                }
            }
            if returns_count {
                if !self
                    .s(a)
                    .node(a.node)
                    .parent
                    .is_some_and(|p| self.s(a).node(p).kind == "ExpressionStatement")
                {
                    self.feasibility_gap.get_or_insert_with(|| {
                        Event::at(self.r, a, "The number of bytes written depends on the output stream.")
                    });
                }
                return Ok(Value::UnknownInt);
            }
            return Ok(Value::Unit);
        }
        if self.r.native_builtin(target, "make") && args.len() == 2 && self.text(args[0]) == "[]int" {
            let n = self.integer(args[1], frame, depth + 1)?;
            if !(1..=1_000_000).contains(&n) {
                return Err(self.gap(
                    a,
                    "Zero-length or large allocations require a separate allocator proof.",
                ));
            }
            // An ignored optional allocator error can leave a nil slice. Explore
            // that continuation as well as success. Some allocators trap first,
            // so failure alone cannot establish a concrete unsafe witness.
            let success = self.decisions.next().ok_or(Stop::Branch)?;
            let n = if success {
                n
            } else {
                self.feasibility_gap.get_or_insert_with(|| Event::at(self.r, a,
                    "This path needs allocation failure to return an empty slice and continue. The allocator can terminate the process instead."));
                0
            };
            let id = self.allocations.len();
            self.allocations.push(Allocation {
                len: n as usize,
                freed: false,
                entries: BTreeMap::new(),
            });
            self.record(a, format!("Allocate {} integers (allocation {}).", n, id + 1));
            return Ok(Value::Slice {
                id,
                start: 0,
                len: n as usize,
            });
        }
        if self.r.native_builtin(target, "assert") && args.len() == 1 {
            if self.assertions {
                match self.expr(args[0], frame, depth + 1)? {
                    Value::Bool(true) => {}
                    Value::Bool(false) => return Err(Stop::Trap),
                    _ => return Err(self.gap(a, "Could not prove whether the assertion terminates this path.")),
                }
            }
            return Ok(Value::Unit);
        }
        if self.r.native_builtin(target, "delete") && args.len() == 1 {
            let val = self.expr(args[0], frame, depth + 1)?;
            self.release(a, val)?;
            return Ok(Value::Unit);
        }
        if self.r.native_builtin(target, "len") && args.len() == 1 {
            return match self.expr(args[0], frame, depth + 1)? {
                Value::Slice { len, .. } => Ok(Value::Int(len as i32)),
                _ => Err(self.gap(a, "The built-in len requires a supported slice header.")),
            };
        }
        let proc = if super::direct_name(self.r, target) {
            self.r
                .symbol(target)
                .and_then(|i| self.procedures.get(&self.r.symbols[i].reference))
                .copied()
        } else {
            None
        };
        let Some(proc) = proc else {
            return Err(self.gap(
                a,
                format!(
                    "Call to '{}': the target or its effects on storage, retained references and other threads have not been proved.",
                    self.text(target)
                ),
            ));
        };
        if args.len() > 1 && args.iter().any(|arg| !matches!(self.kind(*arg), "Literal" | "Ident")) {
            return Err(self.gap(
                a,
                "Multiple nontrivial arguments need an evaluation-order proof before their memory effects can be combined.",
            ));
        }
        let mut values = Vec::new();
        for arg in args {
            let val = self.expr(arg, frame, depth + 1)?;
            if let Value::Slice { id, .. } = val {
                if self.s(proc).node(proc.node).data["pure"] == true && self.allocations[id].freed {
                    return Err(self.gap(
                        arg,
                        "The checked fn requires live input; this argument aliases released storage.",
                    ));
                }
            }
            values.push(val);
        }
        self.record(a, format!("Call '{}'.", self.text(target)));
        self.procedure(proc, &values, depth + 1)
    }
}
