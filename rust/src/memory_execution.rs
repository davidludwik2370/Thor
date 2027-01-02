//! Bounded source interpreter for the closed executable proof. An unhandled
//! node ends the proof at its source position; no default expression is safe.
use super::*;
use std::collections::BTreeMap;
#[path = "memory_access.rs"]
mod access;
use access::{Decision, Op};
#[path = "memory_execution_arenas.rs"]
mod arenas;
#[path = "memory_execution_arrays.rs"]
mod arrays;
#[path = "memory_execution_loops.rs"]
mod loops;
#[path = "memory_execution_nodes.rs"]
mod nodes;
#[path = "memory_execution_fold.rs"]
mod fold;
#[path = "memory_execution_rows.rs"]
mod rows;
#[path = "memory_execution_maps.rs"]
mod maps;
#[path = "memory_execution_sets.rs"]
mod sets;
#[path = "memory_execution_callbacks.rs"]
mod callbacks;
#[path = "memory_execution_switch.rs"]
mod switches;
use callbacks::Target;
pub(super) type AddressNames = HashMap<usize, HashSet<crate::ast::NameId>>;

#[derive(Clone, Copy)]
enum Value {
    Int(i32),
    // Losing the value must not lose the width of later assignments.
    Byte(Option<u8>),
    IntLocal(usize),
    ElementSlot(usize, usize),
    IntAddress(usize),
    Callback(Target),
    CallbackTable(usize),
    CallbackWindow(callbacks::Window),
    Bool(bool),
    UnknownInt,
    UnknownBool,
    // No references. Width, signedness and floating-point behavior are
    // deliberately unknown. Never use this value to choose an execution.
    PlainScalar,
    Text,
    // Assignment copies the entire reference-free value. Its contents have
    // no concrete representation here. Operations needing them must stop.
    PlainAggregate,
    Arguments,
    Fixed(usize),
    RecordArrayType(Ref),
    Results(usize),
    Slice { id: usize, start: usize, len: usize },
    Arena(usize),
    Pointer(Option<usize>),
    Tag(Ref),
    LocalRecord(usize),
    Declaration,
    EmptyRow,
    Map(usize),
    MapRead(usize, usize),
    Set(usize),
    OwnedText(usize),
    MapSlot(usize),
    GrowingRow(usize),
    Buffer { id: usize, len: usize, cap: usize },
    // Call-only borrow of a local slice header. The caller is suspended and
    // the supported operations cannot replace that header or export its address.
    HeaderBorrow { id: usize, start: usize, len: usize },
    Unit,
}
impl Value {
    fn plain_scalar(self) -> bool {
        matches!(self, Value::Int(_) | Value::Byte(_) | Value::UnknownInt | Value::Bool(_) | Value::UnknownBool | Value::PlainScalar)
    }
    // A byte and an integer literal compare exactly. Never use this widening
    // for arithmetic: 255 + 1 has different behavior at the two widths.
    fn comparison_operand(self) -> Self {
        match self {
            Self::Byte(Some(n)) => Self::Int(i32::from(n)),
            other => other,
        }
    }
    // An opaque store must overwrite any earlier precise value, even when
    // made through a subview or a by-reference iteration variable.
    fn stored_byte(self) -> Self {
        match self {
            Self::Byte(_) => self,
            Self::Int(n) => Self::Byte(u8::try_from(n).ok()),
            _ => Self::Byte(None),
        }
    }
}
#[derive(Clone, Copy)]
enum HeapOwner { Slice(usize), Record(usize) }
struct Allocation {
    site: Ref,
    local: bool,
    region: Option<arenas::Region>,
    len: usize,
    freed: bool,
    elements: values::Elements,
    entries: BTreeMap<usize, Value>,
}
type Frame = HashMap<String, Value>;

// A destination is identified by its storage, independently of the value
// it holds. In particular, two subviews can designate the same row slot.
#[derive(Clone, Eq, Hash, PartialEq)]
enum Place {
    Local(String),
    Field(usize, String),
    Row(usize, usize),
    // A fixed binding and every view of it use the same absolute slots.
    Table(usize, usize),
}

// Keep registrations in one stack, including implicit scope cleanup. A
// statement captures its lexical binding, not the contents of a slice or
// a callback table at registration. Its operands run only during unwind.
enum Pending {
    // Restore lexical visibility between defers registered on opposite
    // sides of a declaration. Both variables stay alive until scope exit.
    Restore { local: usize, outer: Value },
    Cleanup(String, Ref, Value, Option<usize>),
    Statement { site: Ref, body: Ref, visible: usize, allocator: Option<usize> },
}
// Propagate exits through nested scopes only after their pending actions
// have run. A switch consumes a break, a loop consumes both loop branches,
// and neither can consume a return.
enum Flow {
    Next,
    Return(Value),
    Break,
    Continue,
    Fallthrough,
}
impl Flow {
    fn loop_exit(self) -> Option<Self> {
        match self {
            Self::Next | Self::Continue => None,
            Self::Break => Some(Self::Next),
            ret @ (Self::Return(_) | Self::Fallthrough) => Some(ret),
        }
    }
}
const MAX_DEPTH: usize = values::NESTING_LIMIT;
pub(super) enum Stop {
    Branch(Ref),
    Trap(Option<Ref>),
    Gap(Event),
    Violation(Event),
}
type Result<T> = std::result::Result<T, Stop>;
pub(super) struct Execution<'a, 's> {
    r: &'a Resolver<'s>,
    procedures: &'a HashMap<Ref, Ref>,
    literal_aggregates: &'a HashSet<Ref>,
    static_slices: &'a HashSet<Ref>,
    // Identity belongs to this execution. Never reuse an allocation ID
    // from a different path, or use the spelling of a local as its key.
    static_backings: HashMap<Ref, usize>,
    folded: &'a values::Folded,
    proofs: Option<&'a crate::fnsafety::Proofs>,
    reader_shapes: Option<Box<values::Shapes<'a, 's>>>,
    allocations: Vec<Allocation>,
    buffers: HashSet<usize>,
    relocated: HashSet<usize>,
    results: Vec<Vec<Value>>,
    output_frames: Vec<(Ref, Vec<String>, crate::semantics::Substitutions)>,
    arenas: arenas::Arenas,
    nodes: nodes::Nodes,
    growing_rows: Vec<rows::Row>,
    maps: maps::Maps,
    sets: Vec<sets::Table>,
    texts: Vec<(String, bool)>,
    callbacks: callbacks::Callbacks,
    address_names: &'a mut AddressNames,
    sequenced_calls: bool,
    heap_cleanup: Vec<(Ref, HeapOwner)>,
    pub(super) calls: Vec<Ref>,
    detailed: bool,
    coverage: &'a mut Coverage,
    arena_allocations: HashSet<(Ref, Option<usize>)>,
    read_only: bool,
    decisions: std::vec::IntoIter<bool>,
    steps: usize,
    assertions: bool,
    odin_bounds: bool,
    pub(super) uses_runtime: bool,
    pub(super) feasibility_gap: Option<Event>,
    trace: Vec<(Ref, String)>,
}

impl<'a, 's> Execution<'a, 's> {
    pub(super) fn new(
        r: &'a Resolver<'s>,
        procedures: &'a HashMap<Ref, Ref>,
        literal_aggregates: &'a HashSet<Ref>,
        static_slices: &'a HashSet<Ref>,
        folded: &'a values::Folded,
        proofs: Option<&'a crate::fnsafety::Proofs>,
        options: &crate::project::Options,
        decisions: Vec<bool>,
        detailed: bool,
        coverage: &'a mut Coverage,
        address_names: &'a mut AddressNames,
    ) -> Self {
        Self {
            r,
            procedures,
            literal_aggregates,
            static_slices,
            static_backings: HashMap::new(),
            folded,
            proofs,
            reader_shapes: None,
            decisions: decisions.into_iter(),
            allocations: vec![],
            buffers: HashSet::new(),
            relocated: HashSet::new(),
            results: vec![],
            output_frames: vec![],
            arenas: arenas::Arenas::default(),
            nodes: nodes::Nodes::default(),
            growing_rows: Vec::new(),
            maps: maps::Maps::default(),
            sets: Vec::new(),
            texts: Vec::new(),
            callbacks: callbacks::Callbacks::default(),
            address_names,
            sequenced_calls: true,
            heap_cleanup: Vec::new(),
            calls: Vec::new(),
            detailed,
            coverage,
            arena_allocations: HashSet::new(),
            read_only: false,
            steps: 0,
            uses_runtime: false,
            assertions: !options.flags.iter().any(|f| f == "-disable-assert"),
            odin_bounds: options.odin_compatible,
            feasibility_gap: None,
            trace: vec![],
        }
    }
    fn plain_enum(&self, t: Ref) -> bool {
        self.kind(t) == "EnumType"
            && self.role(t, "base").is_none()
            && self
                .s(t)
                .group(t.node, "members")
                .iter()
                .all(|m| self.s(t).node(*m).kind == "Ident")
    }
    fn inert_argument(&self, a: Ref, frame: &Frame) -> bool {
        if self.kind(a) == "Ident" && matches!(frame.get(self.text(a)), Some(Value::ElementSlot(..))) {
            return false;
        }
        if self.kind(a) == "Binary" {
            let integer = |key| {
                let e = self.role(a, key)?;
                match self.kind(e) {
                    "Ident" => {
                        if let Some(Value::Int(v)) = frame.get(self.text(e)) {
                            Some(*v)
                        } else {
                            None
                        }
                    }
                    "Literal" if self.s(e).node(e.node).op == "integer" => {
                        self.text(e).parse::<i32>().ok()
                    }
                    _ => None,
                }
            };
            if let (Some(x), Some(y)) = (integer("left"), integer("right")) {
                return match self.s(a).node(a.node).op.as_str() {
                    "+" => x.checked_add(y),
                    "-" => x.checked_sub(y),
                    "*" => x.checked_mul(y),
                    _ => None,
                }
                .is_some();
            }
        }
        matches!(self.kind(a), "Literal" | "Ident" | "ImplicitSelector")
            || self.kind(a) == "Unary"
                && self.s(a).node(a.node).op == "&"
                && self.role(a, "expr").is_some_and(|e| {
                    self.kind(e) == "Ident"
                        && matches!(frame.get(self.text(e)), Some(Value::LocalRecord(_) | Value::IntLocal(_)))
                })
    }
    // A checked scalar fn can be interpreted exactly in the caller's arena
    // only when none of its operations depend on scratch or transfer storage.
    fn scalar_fn_body(&mut self, at: Ref, depth: usize) -> Result<bool> {
        self.step(at, depth)?;
        let s = &self.r.sources[at.file];
        let supported = match self.kind(at) {
            "Ident"
            | "Literal"
            | "Block"
            | "Paren"
            | "Return"
            | "Range"
            | "If"
            | "Binary"
            | "ExpressionStatement" => true,
            "Assignment" => self
                .list(at, "lhs")
                .iter()
                .all(|e| self.kind(*e) == "Ident"),
            "Declaration" => {
                self.role(at, "type").is_none()
                    && self.list(at, "attributes").is_empty()
                    && crate::scoped::names(s, at.node).is_empty()
            }
            "Call" => self.role(at, "callee").is_some_and(|c| {
                self.r.native_builtin(c, "assert")
                    || self.r.native_builtin(c, "min")
                    || self.r.native_builtin(c, "max")
            }),
            _ => false,
        };
        if !supported {
            return Ok(false);
        }
        for &node in &*s.node(at.node).children {
            if !comment_group(s, node) && !self.scalar_fn_body(Ref { node, ..at }, depth + 1)? {
                return Ok(false);
            }
        }
        Ok(true)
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
        Stop::Gap(Event::at(self.r, a, message).with_context(self.r, self.text(a), &self.calls, self.detailed))
    }
    fn record(&mut self, a: Ref, message: impl Into<String>) {
        // Most paths have no violation. Save the exact operation but defer
        // building diagnostic positions until this trace becomes a witness.
        self.trace.push((a,message.into()));
    }
    pub(super) fn take_trace(&mut self) -> Vec<Event> {
        let r = self.r;
        self.trace.drain(..).map(|(at,message)| Event::at(r,at,message)).collect()
    }
    fn step(&mut self, a: Ref, depth: usize) -> Result<()> {
        self.steps += 1;
        let limit = if depth > MAX_DEPTH { Limit::ExecutionDepth }
            else if self.steps > EXECUTION_STEPS { Limit::ExecutionSteps }
            else { return Ok(()); };
        Err(Stop::Gap(Event::limit(self.r, a, limit, &self.calls, self.detailed)))
    }
    pub(super) fn main(&mut self, main: Ref) -> Result<()> {
        self.record(main, "Enter main on the initial thread.");
        self.procedure(main, main, &[], 0).map(|_| ())
    }
    fn procedure(&mut self, proc: Ref, site: Ref, args: &[Value], depth: usize) -> Result<Value> {
        self.step(site, depth)?;
        let recursive = self.calls.contains(&proc)
            && !args.iter().any(|a| matches!(a, Value::Pointer(_)));
        self.calls.push(proc);
        self.coverage.checked(proc);
        let signature = self.field(proc, "type")?;
        let s = &self.r.sources[proc.file];
        if s.node(proc.node).data["pure"] == true && !self.read_only && self.arenas.ambient.is_none()
            && self.sequenced_calls && !has_directive(self.text(proc), &[]) {
            if !recursive || args.iter().all(|v| matches!(v, Value::Int(_))) {
                if let Some(result) = self.owned_call(proc, signature, site, args, depth + 1)? {
                    self.calls.pop();
                    return Ok(result);
                }
            }
        }
        // A recursive checked factory above must independently establish
        // a fresh, live result at each return. Never fall back to the general
        // procedure interpreter for unsupported recursive value calls.
        if recursive {
            self.calls.pop();
            return Err(self.gap(
                site,
                "Recursive calls need a summary covering every invocation's inputs, releases and results. For slice helpers, declare permissions on the proc with @(contract={...}). A borrowed result needs .return_view(source).",
            ));
        }
        let params = self.field(signature, "params")?;
        let mut frame = Frame::new();
        let mut supplied = args.iter();
        for &field in s.node(params.node).children.iter() {
            let f = Ref {
                node: field,
                ..proc
            };
            let annotation = self.role(f, "type");
            let default = self.role(f, "default");
            let graph_call = s.node(proc.node).data["pure"] != true;
            let mut allowed = annotation.is_some_and(|t| {
                matches!(self.text(t), "int" | "bool" | "[]int")
                    || graph_call
                        && (self.kind(t) == "PointerType"
                            || self.r.native_builtin(t, "rune")
                            || self.plain_enum(t))
            });
            if !allowed && graph_call {
                if let Some(t) = annotation {
                    allowed = self.scalar_slice(t, depth + 1)?
                        || (matches!(supplied.as_slice().first(), Some(Value::CallbackWindow(_)))
                            && self.callback_slice_type(t, depth + 1)?)
                        || (matches!(supplied.as_slice().first(), Some(Value::LocalRecord(_)))
                            && self.record_type(t, depth + 1)?.is_some());
                }
            }
            let callback_param = !allowed && graph_call && if let Some(ty)=annotation {
                values::callback_shape(self.r,ty,depth+1,|a,d|self.step(a,d))?.is_some()
            } else { false };
            if self.kind(f) != "Field"
                || !s.group(field, "attributes").is_empty()
                || has_directive(self.text(f), &[])
                || !(allowed || callback_param
                    || graph_call
                        && annotation.is_none()
                        && default.is_some_and(|x| {
                            self.kind(x) == "Literal"
                                || self.r.native_builtin(x, "true")
                                || self.r.native_builtin(x, "false")
                        }))
                || default.is_some_and(|x| {
                    !graph_call
                        || !matches!(self.kind(x), "Literal" | "ImplicitSelector")
                            && !self.r.native_builtin(x, "false")
                            && !self.r.native_builtin(x, "true")
                })
            {
                return Err(self.gap(f,"Parameter type, directive or default requires a calling and storage contract outside this proof."));
            }
            for n in self.list(f, "names") {
                let val = if let Some(v) = supplied.next() {
                    *v
                } else if let Some(d) = default {
                    self.expr(d, &frame, depth + 1)?
                } else {
                    return Err(self.gap(f, "Missing a proven argument binding."));
                };
                if let Value::CallbackTable(owner) = val {
                    if args.iter().any(|other| matches!(other, Value::CallbackWindow(v) if v.owner == owner)) {
                        return Err(self.gap(site, "Passing a callback array with its own slice requires an argument alias proof."));
                    }
                }
                frame.insert(self.text(n).into(), self.bind_table_value(n, val)?);
            }
        }
        if supplied.next().is_some() {
            return Err(self.gap(proc, "Could not match the concrete arguments to this procedure."));
        }
        let mut named_result = None;
        let mut optional_ok = false;
        if let Some(results) = self.role(signature, "results") {
            let fields = &s.node(results.node).children;
            for (index, &field) in fields.iter().enumerate() {
                let f = Ref {
                    node: field,
                    ..proc
                };
                let t = self.field(f, "type")?;
                let names = self.list(f, "names");
                let regular = s.node(proc.node).data["pure"] != true;
                let is_optional = fields.len() == 2
                    && s.node(signature.node).data["optional_ok"] == true
                    && s.node(signature.node).data["optional_allocator_error"] != true
                    && regular;
                let callback_result = regular && (self.kind(t)=="ProcedureType" || self.kind(t)=="Ident")
                    && !matches!(self.text(t),"int"|"bool") && self.callback_type(t,depth+1)?;
                if self.role(f, "default").is_some()
                    || !s.group(field, "attributes").is_empty()
                    || names.len() > 1
                    // A checked fn's one scalar result has no alias or owner
                    // to import, whether named or anonymous. The arena path
                    // interprets the body and still needs explicit returns.
                    || !names.is_empty() && !regular && (self.arenas.ambient.is_some()
                        || !(self.r.native_builtin(t,"int") || self.r.native_builtin(t,"bool")))
                    || fields.len() != 1 && !is_optional
                    || !(matches!(self.text(t), "int" | "bool" | "[]int")
                        || regular && self.kind(t) == "PointerType" || callback_result
                        || regular && self.scalar_slice(t, depth + 1)?)
                    || is_optional
                        && (names.is_empty() || index == 1 && !self.r.native_builtin(t, "bool"))
                {
                    return Err(self.gap(
                        f,
                        "Named or aggregate result storage requires a separate proof.",
                    ));
                }
                optional_ok |= is_optional;
                if let [n] = names.as_slice() {
                    let zero = if self.kind(t) == "PointerType" {
                        Value::Pointer(None)
                    } else if self.r.native_builtin(t, "bool") {
                        Value::Bool(false)
                    } else if self.r.native_builtin(t, "int") {
                        Value::Int(0)
                    } else if regular && self.scalar_slice(t, depth + 1)? {
                        // A named slice result starts with the nil header. A
                        // bare return snapshots the current header before cleanup.
                        Value::EmptyRow
                    } else {
                        return Err(
                            self.gap(t, "This named result needs a zero-initialization proof.")
                        );
                    };
                    frame.insert(self.text(*n).into(), zero);
                    if index == 0 {
                        named_result = Some(self.text(*n).to_owned());
                    }
                }
            }
        }
        if self.arenas.ambient.is_some()
            && !s.node(signature.node).data["calling_convention"]
                .as_str()
                .unwrap_or("")
                .is_empty()
        {
            return Err(self.gap(
                site,
                "This calling convention needs a proof for its inherited allocator.",
            ));
        }
        if self.read_only && s.node(proc.node).data["pure"] == true {
            return Err(self.gap(
                site,
                "This summarized fn needs an argument evaluation-order proof.",
            ));
        }
        if s.node(proc.node).data["pure"] == true {
            if !self.proofs.is_some_and(|p| p.checked_monomorphic(proc)) {
                return Err(self.gap(site, "This call needs a checked fn proof for the selected specialization."));
            }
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
            if self.arenas.ambient.is_some() {
                let body = self.field(proc, "body")?;
                if !args
                    .iter()
                    .all(|v| matches!(v, Value::Int(_) | Value::Bool(_)))
                    || !matches!(self.text(typ), "int" | "bool")
                    || has_directive(self.text(proc), &[])
                    || !self.scalar_fn_body(body, depth + 1)?
                {
                    return Err(self.gap(site,"This checked fn needs a caller proof for its effects under the selected arena allocator."));
                }
                let result = self.block(body, &mut frame, depth + 1)?;
                if let Flow::Return(v @ (Value::Int(_) | Value::Bool(_))) = result {
                    self.calls.pop();
                    return Ok(v);
                }
                return Err(self.gap(
                    site,
                    "The scalar fn did not establish an exact result on this path.",
                ));
            }
            let value = match self.text(typ) {
                "int" => Value::UnknownInt,
                "bool" => Value::UnknownBool,
                "[]int" => {
                    // Follow a direct fresh allocation to obtain an actual
                    // feasible extent for a later caller-side violation. Never
                    // invent a length or assume that an arbitrary fn returns.
                    let body = self.field(proc, "body")?;
                    let expr = match s.node(body.node).children.as_ref() {
                        [stmt] if s.node(*stmt).kind == "Return" => s.group(*stmt, "values"),
                        _ => &[],
                    };
                    if let [node] = expr {
                        let allocation = Ref { node:*node, ..proc };
                        if self.kind(allocation) == "Call" && self.role(allocation, "callee")
                            .is_some_and(|c| self.r.native_builtin(c, "make"))
                            && !has_directive(self.text(proc), &[]) {
                            let value = self.expr(allocation, &frame, depth + 1)?;
                            self.calls.pop();
                            return Ok(value);
                        }
                    }
                    return Err(self.gap(typ, "The fn transfers a fresh result, but its extent and return path are unproved."));
                }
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
                ).with_context(self.r, s.text(proc.node), &self.calls, self.detailed)
            });
            self.calls.pop();
            return Ok(value);
        }
        let body = self.field(proc, "body")?;
        // A trailing optional status is discarded only in the supported single-value contexts.
        // Other signature directives and every body directive retain their usual boundary.
        let text = self.text(proc);
        let sig_end = s.node(body.node).span.start - s.node(proc.node).span.start;
        // Reverse ranges and runtime operands are checked at their AST nodes. Other
        // directives, including those in the procedure signature, still stop.
        let directive = if text.contains('#') || text.contains("f\"") || text.contains("f`") {
            crate::diagnosticcleanup::tokens(text)
                .windows(2)
                .find_map(|pair| {
                    if pair[0] != "#" && !(pair[0] == "f" && pair[1].starts_with(['"', '`'])) {
                        return None;
                    }
                    let start = pair[0].as_ptr() as usize - text.as_ptr() as usize;
                    let end = pair[1].as_ptr() as usize - text.as_ptr() as usize + pair[1].len();
                    let permitted = pair[0]=="f" && s.thor && start>=sig_end &&
                        sets::constant_format(&text[start..end]).is_some() || pair[0] == "#"
                        && (pair[1] == "optional_ok" && optional_ok && end <= sig_end
                            || (pair[1] == "reverse" || s.thor && pair[1] == "runtime") && start >= sig_end);
                    (!permitted).then_some(Span::new(start, end))
                })
        } else {
            None
        };
        if let Some(relative) = directive {
            let start = s.node(proc.node).span.start;
            let span = Span::new(start + relative.start, start + relative.end);
            let token = &s.raw[span.start..span.end];
            let gap = Event::span(s, span,
                "This directive or interpolation requires a lowering rule outside the execution proof.")
                .with_context(self.r, token, &self.calls, self.detailed);
            // A later lowering gap cannot undo a witnessed earlier access.
            // Inspect only complete preceding statements. No positive proof or
            // fallthrough is inferred from a partial procedure.
            let body_span = s.node(body.node).span;
            if body_span.start <= span.start && span.end <= body_span.end {
                if let Err(stop @ (Stop::Violation(_) | Stop::Branch(_) | Stop::Gap(_))) =
                    self.block_before(body, &mut frame, depth + 1, Some(span.start))
                {
                    return Err(stop);
                }
            }
            return Err(Stop::Gap(gap));
        }
        if let Some(value) = self.reduction(proc, args, body, depth + 1)? {
            self.calls.pop();
            return Ok(value);
        }
        let result = match self.block(body, &mut frame, depth + 1)? {
            Flow::Return(value) => value,
            Flow::Next => named_result.as_ref().and_then(|n| frame.get(n)).copied().unwrap_or(Value::Unit),
            Flow::Break | Flow::Continue | Flow::Fallthrough => {
                return Err(self.gap(body, "A control-flow branch escaped its procedure."));
            }
        };
        if matches!(result, Value::HeaderBorrow { .. }) {
            return Err(self.gap(
                site,
                "An escaping slice-header address needs a caller lifetime proof.",
            ));
        }
        self.calls.pop();
        Ok(result)
    }
    fn first_output_name(&self) -> Option<&str> {
        let sig = self.role(*self.calls.last()?, "type")?;
        let results = self.role(sig, "results")?;
        let s = self.s(results);
        let field = s.node(results.node).children.first()?;
        let [name] = s.group(*field, "names") else { return None };
        Some(s.text(*name))
    }
    // Evaluate initializers with the previous binding still visible. Only
    // the binding is saved here. The heap, including changes made through
    // aliases and pointers to hidden locals, is shared across scopes.
    fn bind_local(
        &mut self,
        name: Ref,
        value: Value,
        frame: &mut Frame,
        locals: &mut Vec<String>,
        pending: &mut Vec<Pending>,
    ) -> Result<()> {
        let value = self.bind_table_value(name, value)?;
        let key = self.text(name);
        if let Some(&outer) = frame.get(key) {
            // Named returns address a particular output slot implicitly.
            // Do not accidentally redirect them to a closer local.
            if self.first_output_name() == Some(key) || locals.iter().any(|n| n == key) {
                return Err(self.gap(name, "This declaration needs a distinct local or result binding."));
            }
            pending.push(Pending::Restore { local: locals.len(), outer });
        }
        locals.push(key.to_owned());
        frame.insert(key.to_owned(), value);
        Ok(())
    }
    fn block(&mut self, at: Ref, frame: &mut Frame, depth: usize) -> Result<Flow> {
        self.block_before(at, frame, depth, None)
    }
    fn block_before(&mut self, at: Ref, frame: &mut Frame, depth: usize, stop: Option<usize>) -> Result<Flow> {
        self.step(at, depth)?;
        let inherited = self.arenas.ambient;
        let mut pending = Vec::new();
        let mut locals = Vec::new();
        // The backing storage belongs to the declaration's lexical scope,
        // even when the slice header is copied, reassigned or returned.
        let mut literal_backings = Vec::new();
        let mut flow = Flow::Next;
        let src = &self.r.sources[at.file];
        let statements: &[NodeId] = match self.kind(at) {
            "Case" => src.group(at.node, "body"),
            "Block" => &src.node(at.node).children,
            "Return" | "Assignment" | "ExpressionStatement" | "If" | "Switch" | "Range" | "For" =>
                std::slice::from_ref(&at.node),
            _ => return Err(self.gap(at, "Cannot establish the scope of cleanup for this statement.")),
        };
        for (ordinal, &node) in statements.iter().enumerate() {
            if comment_group(src, node) {
                continue;
            }
            if stop.is_some_and(|offset| self.r.sources[at.file].node(node).span.end > offset) {
                // This is not a scope exit. In particular, pending defers have not run.
                return Ok(Flow::Next);
            }
            let a = Ref { node, ..at };
            self.step(a, depth)?;
            // A sibling argument may execute in either order. In a read-only
            // evaluation only successful, nonmutating paths may supply values.
            if self.read_only && !matches!(self.kind(a), "Block" | "If" | "Return" | "Declaration")
            {
                return Err(self.gap(
                    a,
                    "The argument evaluation has effects whose order is not established.",
                ));
            }
            match self.kind(a) {
                "Block" => flow = self.block(a, frame, depth + 1)?,
                // Importing an already reviewed namespace introduces names only.
                // Every following call still has to resolve its own target.
                "Using"
                    if matches!(self.s(a).group(a.node, "values"), [v] if
                    self.s(a).node(*v).kind == "Ident"
                    && self.r.lookup(Ref {node:*v, ..a}, self.s(a).text(*v)).is_none()
                    && self.r.namespace_imports(a.file, self.s(a).text(*v)) == ["vendor:raylib"]
                    && self.r.standard_library(a, "vendor:raylib")) => {}
                "Declaration" => {
                    if self.read_only && !crate::scoped::names(self.s(a),a.node).is_empty() {return Err(self.gap(a,"The argument schedules cleanup."));}
                    let names = self.list(a, "names");
                    let expr = self.list(a, "values");
                    if let [name] = names.as_slice() {
                        let ty = self.role(a,"type");
                        if (ty.is_some_and(|t|self.kind(t)=="ArrayType") || ty.is_none()
                            && expr.first().is_some_and(|e|matches!(self.kind(*e),"Compound"|"Selector")
                                || self.kind(*e)=="Ident" && matches!(frame.get(self.text(*e)),Some(Value::Fixed(_)))))
                            && expr.len()<=1 && self.kind(*name)=="Ident"
                            && (src.node(a.node).mutable || src.node(a.node).immutable)
                            && plain_local_attributes(src,a.node) && crate::scoped::names(src,a.node).is_empty()
                            && src.node(a.node).data["using_field"] != true {
                            if let Some(value)=self.fixed_local(*name,ty,expr.first().copied(),frame,depth+1)? {
                                if let Value::Slice { id, .. } = value {
                                    if !self.is_static_backing(id) { literal_backings.push(id); }
                                }
                                self.bind_local(*name, value, frame, &mut locals, &mut pending)?;
                                continue;
                            }
                        }
                    }
                    if let (Some(ty), [name]) = (self.role(a,"type"),names.as_slice()) {
                        if self.kind(*name)=="Ident" && expr.len()<=1
                            && plain_local_attributes(self.s(a),a.node) && crate::scoped::names(self.s(a),a.node).is_empty()
                            && self.s(a).node(a.node).data["using_field"] != true {
                            if let Some(value) = self.typed_dispatch_value(*name,ty,expr.first().copied(),frame,depth+1)? {
                                self.bind_local(*name, value, frame, &mut locals, &mut pending)?;
                                continue;
                            }
                            if matches!(self.kind(ty),"ArrayType"|"Ident")
                                && !matches!(self.text(ty),"int"|"bool"|"rune")
                                && self.scalar_slice(ty,depth+1)? {
                                let init = match expr.first() {
                                    None => Value::EmptyRow,
                                    Some(v) => match self.expr(*v,frame,depth+1)? {
                                        Value::Pointer(None) | Value::EmptyRow => Value::EmptyRow,
                                        value @ Value::Slice{id,..} if self.allocations[id].elements.flat() => value,
                                        _ => return Err(self.gap(*v,"The slice initializer needs a proved backing and element type.")),
                                    },
                                };
                                self.bind_local(*name, init, frame, &mut locals, &mut pending)?;
                                continue;
                            }
                        }
                    }
                    if expr.is_empty() && self.role(a,"type").is_some_and(|t|self.kind(t)=="PointerType")
                        && plain_local_attributes(self.s(a), a.node) && !names.is_empty() {
                        for &n in &names {
                            self.step(n,depth+1)?;
                            if self.kind(n)!="Ident" {return Err(self.gap(n,"This pointer binding needs a distinct local declaration."));}
                            self.bind_local(n, Value::Pointer(None), frame, &mut locals, &mut pending)?;
                        }
                        continue;
                    }
                    if expr.is_empty() && !names.is_empty() && plain_local_attributes(self.s(a), a.node)
                        && crate::scoped::names(self.s(a), a.node).is_empty() && self.s(a).node(a.node).data["using_field"] != true {
                        if let Some(ty) = self.role(a, "type").filter(|t| matches!(self.kind(*t), "Ident" | "StructType")) {
                            if let Some(layout) = self.record_type(ty, depth + 1)? {
                                for &name in &names {
                                    if self.kind(name) != "Ident" {
                                        return Err(self.gap(name, "Each local record needs a distinct binding."));
                                    }
                                    let id = self.new_record(name, layout, false, depth + 1)?;
                                    self.bind_local(name, Value::LocalRecord(id), frame, &mut locals, &mut pending)?;
                                }
                                continue;
                            }
                        }
                    }
                    if let ([name],[v])=(names.as_slice(),expr.as_slice()) {
                        let decl=&self.s(a).node(a.node);
                        if !decl.mutable && !decl.immutable && self.role(a,"type").is_none() && plain_local_attributes(self.s(a), a.node)
                            && !frame.contains_key(self.text(*name)) {
                            if matches!(self.kind(*v),"Procedure"|"ProcedureType"|"ArrayType"|"DynamicArrayType"|"StructType") {
                                locals.push(self.text(*name).into());
                                frame.insert(self.text(*name).into(),Value::Declaration);
                                continue;
                            }
                            let callback = match self.kind(*v) {
                                "Compound" => self.callback_literal(*v,frame,depth+1)?,
                                "Ident"|"Selector"=>self.named_callback(*v,depth+1)?.map(|p|Value::Callback(Target::Body(p))),
                                _=>None,
                            };
                            if let Some(cb)=callback {
                                locals.push(self.text(*name).into());
                                frame.insert(self.text(*name).into(),cb);
                                continue;
                            }
                            if self.kind(*v)=="Literal" {
                                let val=self.expr(*v,frame,depth+1)?;
                                locals.push(self.text(*name).into());
                                frame.insert(self.text(*name).into(),val);
                                continue;
                            }
                        }
                    }
                    if let [name] = names.as_slice() {
                        if expr.is_empty() && self.kind(*name) == "Ident"
                            && plain_local_attributes(self.s(a), a.node)
                            && crate::scoped::names(self.s(a), a.node).is_empty() {
                            if let Some(ty) = self.role(a, "type").filter(|t| self.kind(*t) == "MapType") {
                                let table = self.make_map(a, ty, true)?;
                                self.bind_local(*name, table, frame, &mut locals, &mut pending)?;
                                continue;
                            }
                        }
                        if expr.is_empty() && plain_local_attributes(self.s(a), a.node)
                            && self.role(a,"type").is_some_and(|t| self.r.library_member(t,"core:mem/virtual").as_deref()==Some("Arena")) {
                            let id = self.arenas.declare();
                            self.bind_local(*name, Value::Arena(id), frame, &mut locals, &mut pending)?;
                            continue;
                        }
                    }
                    if let ([first, second], [value]) = (names.as_slice(), expr.as_slice()) {
                        if self.bind_map_results(a, [*first, *second], *value, frame, &mut locals, depth)? {
                            continue;
                        }
                    }
                    // Parallel slice declarations evaluate against the old
                    // scope. Keep the original storage identity and offsets
                    // when the new bindings are later swapped or deferred.
                    if names.len() > 1 && names.len() == expr.len()
                        && self.role(a, "type").is_none() && plain_local_attributes(src, a.node)
                        && crate::scoped::names(src, a.node).is_empty()
                        && (src.node(a.node).mutable || src.node(a.node).immutable)
                        && src.node(a.node).data["using_field"] != true
                        && names.iter().all(|&n| self.kind(n) == "Ident" && self.text(n) != "_")
                        && expr.iter().all(|&e| self.direct_view(e, frame)
                            || self.kind(e) == "Ident" && matches!(frame.get(self.text(e)),
                                Some(Value::Slice { .. } | Value::EmptyRow))) {
                        let mut values = Vec::with_capacity(names.len());
                        for &e in &expr {
                            values.push(self.expr(e, frame, depth + 1)?);
                        }
                        for (&name, value) in names.iter().zip(values) {
                            self.bind_local(name, value, frame, &mut locals, &mut pending)?;
                        }
                        self.coverage.checked(a);
                        continue;
                    }
                    if let [call] = expr.as_slice() {
                        if names.len() > 1 && self.kind(*call)=="Call" && self.role(a,"type").is_none()
                            && plain_local_attributes(src,a.node) && crate::scoped::names(src,a.node).is_empty()
                            && (src.node(a.node).mutable || src.node(a.node).immutable)
                            && names.iter().all(|n| self.kind(*n)=="Ident" && self.text(*n)!="_")
                            && self.role(*call,"callee").and_then(|t| self.r.symbol(t))
                                .and_then(|i| self.procedures.get(&self.r.symbols[i].reference))
                                .is_some_and(|p| self.s(*p).node(p.node).data["pure"] == true) {
                            let Value::Results(group) = self.expr(*call,frame,depth+1)? else {
                                return Err(self.gap(*call,"The callee needs a checked ownership summary for each result."));
                            };
                            let values=std::mem::take(&mut self.results[group]);
                            if values.len()!=names.len() { return Err(self.gap(a,"The result count changed.")); }
                            for (&name,value) in names.iter().zip(values) {
                                self.bind_local(name,value,frame,&mut locals,&mut pending)?;
                            }
                            self.coverage.checked(a);
                            continue;
                        }
                    }
                    if names.len() != 1
                        || expr.len() != 1
                        || self.role(a, "type").is_some()
                        || !plain_local_attributes(self.s(a), a.node)
                        || !self.s(a).node(a.node).mutable && !self.s(a).node(a.node).immutable
                    {
                        if names.len() != 1 || expr.len() > 1 {
                            return Err(self.gap(a, "The declaration binds multiple names or values. Vet needs the storage and aliases of each result."));
                        }
                        if let Some(typ) = self.role(a, "type") {
                            return Err(self.gap(
                                typ,
                                "Vet needs the storage and initialization effects of this explicitly typed local.",
                            ));
                        }
                        return Err(self.gap(
                            a,
                            "Vet needs the initialization and storage effects of this local declaration.",
                        ));
                    }
                    let name = self.text(names[0]).to_owned();
                    let value = match (self.kind(expr[0]), frame.get(self.text(expr[0]))) {
                        ("Interpolation",_) => self.format_owner(expr[0])?,
                        ("Ident", Some(&Value::Map(id))) => self.snapshot_map(expr[0], id)?,
                        ("Ident", Some(&Value::LocalRecord(id))) => self.copy_record(expr[0], id, depth + 1)?,
                        _ => self.expr(expr[0], frame, depth + 1)?,
                    };
                    let value = self.new_integer_binding(names[0],value);
                    if matches!(value,Value::LocalRecord(_)) && !crate::scoped::names(self.s(a),a.node).is_empty() {return Err(self.gap(a,"Scoped record cleanup requires a separate proof."));}
                    if let Value::Slice { id, .. } = value {
                        self.record(names[0], format!("Bind '{name}' to allocation {}.", id + 1));
                    } else if let Value::Set(id) = value {
                        self.record(names[0], format!("Bind '{name}' to set table {}.", id + 1));
                    }
                    self.bind_local(names[0], value, frame, &mut locals, &mut pending)?;
                    if !crate::scoped::names(self.s(a), a.node).is_empty() {
                        pending.push(Pending::Cleanup(name, a, value, self.arenas.ambient));
                    }
                }
                "Defer" => {
                    let stmt = self.field(a, "stmt")?;
                    let late = Pending::Statement {
                        site: a, body: stmt, visible: locals.len(), allocator: self.arenas.ambient,
                    };
                    if matches!(self.kind(stmt), "Block" | "Assignment" | "If" | "Switch" | "Range" | "For") {
                        pending.push(late);
                        continue;
                    }
                    if self.kind(stmt) != "ExpressionStatement" {
                        return Err(self.gap(a, "This deferred control flow needs a scope-exit proof."));
                    }
                    let call = self.field(stmt, "expr")?;
                    let callee = self.field(call, "callee")?;
                    let args = self.list(call, "args");
                    if let Some((name,id)) = self.arena_operand(call,"arena_destroy",frame) {
                        pending.push(Pending::Cleanup(name,a,Value::Arena(id),self.arenas.ambient));
                        continue;
                    }
                    if self.kind(call) == "Call"
                        && !self.r.native_builtin(callee, "delete")
                        && !self.r.native_builtin(callee, "free")
                    {
                        pending.push(late);
                        continue;
                    }
                    // A full view of a fixed local has the same address and
                    // length at exit, even after a whole-array assignment.
                    // No endpoint or receiver expression is evaluated early.
                    if let [view] = args.as_slice() {
                        if self.kind(call) == "Call" && self.r.native_builtin(callee, "delete")
                            && self.kind(*view) == "Slice" && self.role(*view, "low").is_none()
                            && self.role(*view, "high").is_none()
                        {
                            let base = self.field(*view, "expr")?;
                            if self.kind(base) == "Ident" {
                                if let Some(&value @ Value::Fixed(_)) = frame.get(self.text(base)) {
                                    pending.push(Pending::Cleanup(self.text(base).to_owned(), a, value, self.arenas.ambient));
                                    continue;
                                }
                            }
                        }
                    }
                    if self.kind(call) != "Call"
                        || !(self.r.native_builtin(callee, "delete") || self.r.native_builtin(callee, "free"))
                        || args.len() != 1
                        || self.kind(args[0]) != "Ident"
                    {
                        return Err(self.gap(
                            a,
                            "Deferred effects require a proof of the saved storage and cleanup order.",
                        ));
                    }
                    let name = self.text(args[0]).to_owned();
                    let val = if let Some(id)=self.map_binding(args[0],frame) {Value::Map(id)} else {self.expr(args[0], frame, depth + 1)?};
                    if self.r.native_builtin(callee, "free") != matches!(val, Value::Pointer(_)) {
                        return Err(self.gap(call, "This cleanup needs a verified contract for its operand."));
                    }
                    pending.push(Pending::Cleanup(name, a, val,self.arenas.ambient));
                }
                "Branch" | "Other" if self.role(a, "label").is_none() => {
                    flow = match (src.node(node).op.as_str(), self.text(a).trim()) {
                        ("break", "break") => Flow::Break,
                        ("continue", "continue") => Flow::Continue,
                        ("fallthrough", "fallthrough") if self.kind(at) == "Case" => Flow::Fallthrough,
                        _ => return Err(self.gap(a, "This branch needs a verified destination.")),
                    };
                }
                "Return" => {
                    let values = self.list(a, "values");
                    // Native returns snapshot values before unwinding. A
                    // later write to a named slot can change what another
                    // defer sees, but cannot redirect the returned header.
                    if let Some((proc, outputs,_)) = self.output_frames.last() {
                        if self.calls.last()==Some(proc) && outputs.len()>1 {
                            let group = if values.is_empty() {
                                outputs.iter().map(|n| frame.get(n).copied().ok_or_else(||
                                    self.gap(a,"The named result has no established owner."))).collect::<Result<Vec<_>>>()?
                            } else if values.len()==outputs.len() && values.iter().all(|v|self.kind(*v)=="Ident") {
                                values.into_iter().map(|v|self.expr(v,frame,depth+1)).collect::<Result<Vec<_>>>()?
                            } else {
                                return Err(self.gap(a,"Bind each returned owner before the simultaneous transfer."));
                            };
                            flow=Flow::Return(Value::Results(self.results.len()));
                            self.results.push(group);
                            self.coverage.checked(a);
                            break;
                        }
                    }
                    flow = Flow::Return(match values.as_slice() {
                        [] => if let Some(name) = self.first_output_name() {
                            *frame.get(name).ok_or_else(|| self.gap(a, "Missing named result at return."))?
                        } else { Value::Unit },
                        [v] => {
                            let value = self.expr(*v, frame, depth + 1)?;
                            // An explicit return writes the named result before
                            // even the innermost scope runs its deferred calls.
                            // In particular, defer delete(out) sees this value.
                            if let Some(name) = self.first_output_name() {
                                let slot = frame.get_mut(name).ok_or_else(|| {
                                    self.gap(a, "Cannot identify the named result at this return.")
                                })?;
                                *slot = value;
                            }
                            value
                        }
                        _ => return Err(self.gap(a, "Multiple returned owners require a transfer proof.")),
                    });
                }
                "ExpressionStatement" => {
                    let expr=self.field(a,"expr")?;
                    if self.buffers.is_empty() || !self.buffer_statement(expr,frame,depth+1)? {
                        self.expr(expr,frame,depth+1)?;
                    }
                }
                "Assignment" => {
                    let lhs = self.list(a, "lhs");
                    let rhs = self.list(a, "rhs");
                    if let ([dest],[source])=(lhs.as_slice(),rhs.as_slice()) {
                        if self.s(a).node(a.node).op=="-=" && self.kind(*dest)=="Ident" {
                            if let Some(&Value::Set(id))=frame.get(self.text(*dest)) {
                                self.edit_set(a,id,Some(*source),frame)?;
                                self.coverage.checked(a);
                                continue;
                            }
                        }
                        if self.scalar_store(a,*dest,*source,frame,depth+1)? {self.coverage.checked(a); continue;}
                    }
                    if self.s(a).node(a.node).op=="=" && lhs.len()>1 && lhs.len()==rhs.len()
                        && lhs.iter().all(|v|self.kind(*v)=="Ident" && matches!(frame.get(self.text(*v)),Some(Value::Pointer(_))))
                        && rhs.iter().all(|v|self.kind(*v)=="Selector" && self.role(*v,"expr").is_some_and(|e|self.kind(e)=="Ident")) {
                        let mut values=Vec::with_capacity(lhs.len());
                        for e in rhs {let v=self.expr(e,frame,depth+1)?;if !matches!(v,Value::Pointer(_)) {return Err(self.gap(e,"The parallel store requires pointer values."));}values.push(v);}
                        for (dest,value) in lhs.iter().zip(values){frame.insert(self.text(*dest).into(),value);}
                        continue;
                    }
                    if src.node(node).op == "=" && !lhs.is_empty() && lhs.len() == rhs.len()
                        && self.kind(lhs[0]) == "Index" && self.kind(rhs[0]) == "Compound"
                        && self.store_records(&lhs, &rhs, frame, depth + 1)? {
                        self.coverage.checked(a);
                        continue;
                    }
                    if src.node(node).op == "=" && !lhs.is_empty() && lhs.len()==rhs.len()
                        && self.kind(lhs[0])=="Index" && self.kind(rhs[0])=="Index"
                        && self.move_records(&lhs, &rhs, frame, depth + 1)? {
                        self.coverage.checked(a);
                        continue;
                    }
                    if self.s(a).node(a.node).op=="=" && self.swap_fields(&lhs,&rhs,frame,depth+1)? {continue;}
                    if src.node(node).op == "=" && lhs.len() > 1 && lhs.len() == rhs.len() {
                        self.parallel_store(&lhs, &rhs, frame, depth + 1)?;
                        self.coverage.checked(a);
                        continue;
                    }
                    if self.s(a).node(a.node).op != "=" || lhs.len() != 1 || rhs.len() != 1 {
                        return Err(self.gap(
                            a,
                            "Compound or parallel assignment needs an evaluation-order and alias proof.",
                        ));
                    }
                    if self.allocator_slot(lhs[0]) {
                        let Some((_,id))=self.arena_operand(rhs[0],"arena_allocator",frame) else {
                            return Err(self.gap(rhs[0],"Cannot identify the lifetime of this ambient allocator."));
                        };
                        self.allocation_region(a,Some(id))?;
                        self.arenas.ambient=Some(id);
                    } else if let Some(id)=self.map_index(lhs[0],frame) {
                        self.map_store(a,lhs[0],id,rhs[0],frame,depth+1)?;
                    } else if let Some(slot) = self.map_slot_binding(lhs[0], frame) {
                        self.map_write_slot(lhs[0], slot, rhs[0], frame, depth + 1)?;
                    } else if self.kind(lhs[0]) == "Index" {
                        let base=self.field(lhs[0],"expr")?;
                        if let Some(id)=self.table_binding(base,frame) {
                            self.store_callback(lhs[0],id,rhs[0],frame,depth+1)?;
                            self.coverage.checked(a);
                            continue;
                        }
                        if !matches!(self.kind(rhs[0]), "Ident" | "Literal") && !(self.kind(rhs[0])=="Binary" && self.inert_argument(rhs[0],frame))
                            && !(self.kind(base) == "Ident"
                                && matches!(frame.get(self.text(base)), Some(Value::Fixed(id) | Value::Slice { id, .. })
                                    if self.allocations[*id].elements == values::Elements::Slices
                                        && self.live(a,*id).is_ok())
                                && self.known_slot(lhs[0], frame)
                                && self.stable_view(rhs[0], frame, depth + 1)?)
                        {
                            return Err(self.gap(
                                a,
                                "The indexed assignment has a computed right side; its evaluation order needs a proof.",
                            ));
                        }
                        let slot=self.index(lhs[0],frame,depth+1)?;
                        let value=self.expr(rhs[0],frame,depth+1)?;
                        let Some((id,index))=slot else {
                            if matches!(value,Value::Int(_)|Value::UnknownInt) {continue;}
                            return Err(self.gap(a,"A scalar row cannot store this reference."));
                        };
                        self.require_writable(lhs[0], id)?;
                        if self.allocations[id].elements == values::Elements::Strings && matches!(value, Value::Text) {
                            // Only immutable process text, literals and zero
                            // strings have this tag. No releasable payload.
                            self.live(a, id)?;
                            continue;
                        }
                        if self.allocations[id].elements == values::Elements::Bytes && value.plain_scalar() {
                            self.live(a, id)?;
                            self.allocations[id].entries.insert(index, value.stored_byte());
                            continue;
                        }
                        if self.allocations[id].elements == values::Elements::Plain && value.plain_scalar() {
                            self.live(a, id)?;
                            self.store_plain(id, index, value);
                            continue;
                        }
                        if !(matches!(value,Value::Int(_)) && self.allocations[id].elements==values::Elements::Integers ||
                            self.allocations[id].elements==values::Elements::Pointers && matches!(value, Value::Pointer(_) | Value::IntAddress(_)) ||
                            self.allocations[id].elements==values::Elements::Slices && matches!(value,Value::Slice{id:child,..} if self.allocations[child].elements==values::Elements::Integers)) {
                            return Err(self.gap(a,"The stored value needs a different element or alias contract."));
                        }
                        self.live(a, id)?;
                        self.allocations[id].entries.insert(index, value);
                    } else if self.kind(lhs[0]) == "Deref" {
                        let base = self.field(lhs[0], "expr")?;
                        if !self.sequenced_calls || self.kind(base) != "Ident" || !self.inert_argument(rhs[0],frame) {
                            return Err(self.gap(a, "This indirect write needs a separate evaluation-order proof."));
                        }
                        let ptr = self.expr(base, frame, depth + 1)?;
                        let value = self.expr(rhs[0], frame, depth + 1)?;
                        self.store_cell(lhs[0], ptr, value)?;
                    } else if self.kind(lhs[0])=="Selector" {
                        if !self.inert_argument(rhs[0],frame)
                            && !(self.graph_operand(lhs[0],frame,depth+1)?
                                && (self.graph_operand(rhs[0],frame,depth+1)? || self.stable_view(rhs[0],frame,depth+1)?)) {
                            return Err(self.gap(a,"A computed field store needs an evaluation-order proof."));
                        }
                        let (id,name)=self.record_place(lhs[0],frame,depth+1)?;
                        let val=self.expr(rhs[0],frame,depth+1)?;
                        self.write_record(a,id,name,val)?;
                    } else if self.kind(lhs[0]) == "Ident" {
                        if let Some(&Value::Fixed(id))=frame.get(self.text(lhs[0])) {
                            self.replace_fixed(id,rhs[0],frame,depth+1)?;
                            self.coverage.checked(a);
                            continue;
                        }
                        if self.kind(rhs[0]) == "Ident" {
                            if let (Some(&Value::LocalRecord(dst)), Some(&Value::LocalRecord(src))) =
                                (frame.get(self.text(lhs[0])), frame.get(self.text(rhs[0])))
                            {
                                self.assign_record(a, dst, src, depth + 1)?;
                                continue;
                            }
                        }
                        let value = self.expr(rhs[0], frame, depth + 1)?;
                        let name = self.text(lhs[0]);
                        if name != "_" {
                            let slot = frame.get_mut(name).ok_or_else(|| {
                                self.gap(
                                    a,
                                    "A store outside the current frame may affect global or borrowed storage.",
                                )
                            })?;
                            if matches!(slot,Value::Arena(_)|Value::LocalRecord(_)) || matches!(value,Value::LocalRecord(_)) {
                                return Err(self.gap(a,"Replacing the backing record of an arena needs an ownership proof."));
                            }
                            *slot = match *slot {
                                Value::CallbackTable(owner) => {
                                    self.assign_table(a, owner, value)?;
                                    *slot
                                }
                                Value::Byte(_) if value.plain_scalar() => value.stored_byte(),
                                // An untyped literal takes the destination's
                                // type. A scalar of unknown width cannot
                                // acquire int arithmetic by reassignment.
                                Value::PlainScalar if value.plain_scalar() => Value::PlainScalar,
                                _ => value,
                            };
                        }
                    } else {
                        return Err(self.gap(lhs[0], "Cannot establish which live allocation receives this store."));
                    }
                }
                "Switch" => {
                    if self.role(a,"init").is_some() || self.role(a,"label").is_some() {return Err(self.gap(a,"This switch requires a separate scope proof."));}
                    let tag=if let Some(e)=self.role(a,"expr"){self.expr(e,frame,depth+1)?}else{Value::Bool(true)};
                    let cases=self.field(a,"body")?;
                    let mut selected=None;
                    let mut otherwise=None;
                    let arms = &src.node(cases.node).children;
                    'cases: for (i, &node) in arms.iter().enumerate() {
                        if comment_group(src,node){continue;}
                        let case=Ref{node,..at};self.step(case,depth+1)?;
                        if self.kind(case)!="Case" {return Err(self.gap(case,"Unknown switch arm."));}
                        let alternatives=self.list(case,"types");
                        if alternatives.is_empty(){otherwise=Some((i,case));}
                        for cond in alternatives {
                            if self.matches_case(tag,cond,frame,depth+1)? {selected=Some((i,case));break 'cases;}
                        }
                    }
                    if let Some((i, arm)) = selected.or(otherwise) {
                        flow = self.block(arm, frame, depth + 1)?;
                        // Fallthrough takes the next body after cleanup, without
                        // testing its selector. Charge every visited arm.
                        let mut rest = arms[i + 1..].iter().copied().filter(|&n| !comment_group(src, n));
                        while matches!(flow, Flow::Fallthrough) {
                            let node = rest.next().ok_or_else(|| self.gap(arm, "Missing fallthrough destination."))?;
                            let next = Ref { node, ..at };
                            self.step(next, depth + 1)?;
                            if self.kind(next) != "Case" {
                                return Err(self.gap(next, "Unknown fallthrough destination."));
                            }
                            flow = self.block(next, frame, depth + 1)?;
                        }
                        if matches!(flow, Flow::Break) { flow = Flow::Next; }
                    }
                }
                "If" => {
                    if self.role(a, "init").is_some() {
                        return Err(self.gap(a, "Conditional initialization requires a separate scope proof."));
                    }
                    let condition = self.field(a, "cond")?;
                    let cond = self.expr(condition, frame, depth + 1)?;
                    let taken = self.condition(cond, condition)?;
                    self.record(a, format!("The condition evaluates to {taken}."));
                    if let Some(arm) = self.role(a, if taken { "body" } else { "else" }) {
                        flow = self.block(arm, frame, depth + 1)?;
                    }
                }
                "For" if self.role(a,"cond").is_some() && self.nodes.has_objects() => {
                    flow = self.graph_loop(a, frame, depth + 1)?;
                }
                "Range" => {
                    let range = self.field(a, "expr")?;
                    if let Some(id)=self.table_source(range,frame,depth+1)? {
                        flow=self.table_range(a,range,id,frame,depth+1)?;
                        self.coverage.checked(a);
                        if !matches!(flow, Flow::Next) {break;}
                        continue;
                    }
                    // The only observable effects of this tail are synchronous
                    // output and writes to storage in a private, dying arena.
                    let private=self.arenas.ambient.and_then(|id|self.arenas.current(id).map(|r|(id,r)));
                    if let Some((id,region))=private {
                        let top=self.calls.last().copied();
                        if stop.is_none() && !self.read_only && self.kind(range)!="Binary"
                            && top.is_some_and(|p|self.role(p,"body")==Some(at) && self.role(p,"type").is_some_and(|t|self.role(t,"results").is_none()))
                            && matches!(pending.as_slice(),[Pending::Cleanup(name,_,Value::Arena(owner),_)] if *owner==id && locals.contains(name)) {
                            self.private_loops(at,&statements[ordinal..],frame,region,depth+1)?;
                            self.feasibility_gap.get_or_insert_with(||Event::at(self.r,a,
                                "The row loops have safe memory effects. Reaching later operations can depend on runtime bounds or allocation outcomes.")
                                .with_context(self.r,self.r.sources[a.file].text(a.node),&self.calls,self.detailed));
                            break;
                        }
                    }
                    if self.kind(range) == "Ident"
                        && matches!(frame.get(self.text(range)), Some(Value::Fixed(_) | Value::Slice { .. }))
                    {
                        flow = self.sequence_range(a, range, frame, depth + 1)?;
                        self.coverage.checked(a);
                        if !matches!(flow, Flow::Next) { break; }
                        continue;
                    }
                    let bindings = self.list(a, "names");
                    if !self.s(a).node(a.node).op.is_empty()
                        || self.role(a, "value_type").is_some()
                        || self.role(a, "index_type").is_some()
                        || self.kind(range) != "Binary"
                        || self.s(a).node(range.node).op != "..<"
                        || bindings.len() != 1
                        || self.role(a, "init").is_some()
                    {
                        return Err(self.gap(
                            range,
                            "The loop needs an invariant for the storage live at each iteration.",
                        ));
                    }
                    let lo = self.integer(self.field(range, "left")?, frame, depth + 1)?;
                    let hi = self.integer(self.field(range, "right")?, frame, depth + 1)?;
                    let name = self.text(bindings[0]).to_owned();
                    if frame.contains_key(&name) {
                        return Err(self.gap(a, "The loop binding shadows tracked storage."));
                    }
                    if lo<hi {
                        if let Some((make,delete))=self.scratch_loop(self.field(a,"body")?) {
                            self.step(make,depth+2)?;
                            self.step(delete,depth+2)?;
                            self.coverage.checked(make);
                            self.coverage.checked(delete);
                            self.coverage.checked(a);
                            self.coverage.reclaimed.observe(make,true);
                            self.record(a,"Each iteration releases its own temporary and preserves outer storage.");
                            continue;
                        }
                    }
                    for index in lo..hi {
                        frame.insert(name.clone(), Value::Int(index));
                        self.record(a, format!("Loop iteration {name} = {index}."));
                        let iteration = self.block(self.field(a, "body")?, frame, depth + 1)?;
                        if let Some(exit) = iteration.loop_exit() {
                            flow = exit;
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
            // A jump out of this statement list bypasses its successor.
            // Observe both outcomes, across all iterations and paths. A
            // break consumed by the switch has already become Next.
            if !self.coverage.pending.is_empty() && self.calls.len() == 1 && stop.is_none()
                && matches!(self.kind(a), "If" | "Switch")
            {
                let next = statements[ordinal + 1..].iter().copied().find(|&n| !comment_group(src, n));
                if let Some(node) = next.filter(|&n| src.node(n).kind == "ExpressionStatement") {
                    if let Some(expr) = src.role(node, "expr") {
                        let site = Ref { node: expr, ..at };
                        if self.coverage.pending.contains(&site) {
                            let old = self.coverage.bypassed.entry(site).or_default();
                            *old = decision::observe(*old, !matches!(flow, Flow::Next));
                        }
                    }
                }
            }
            self.coverage.checked(a);
            if !matches!(flow, Flow::Next) {
                break;
            }
        }
        if stop.is_some() && matches!(flow, Flow::Next) {
            return Ok(Flow::Next);
        }
        let exit_allocator = self.arenas.ambient;
        let mut declarations = None;
        let mut hidden = HashMap::new();
        for action in pending.into_iter().rev() {
            let (name, site, original, allocator) = match action {
                Pending::Restore { local, outer } => {
                    let inner = frame.insert(locals[local].clone(), outer)
                        .ok_or_else(|| self.gap(at, "Missing inner binding during unwind."))?;
                    hidden.insert(local, inner);
                    continue;
                }
                Pending::Cleanup(name, site, original, allocator) => (name, site, original, allocator),
                Pending::Statement { site, body, visible, allocator } => {
                    // This interpreter indexes the frame by spelling. A later
                    // declaration must never redirect an earlier deferred use.
                    if visible < locals.len() {
                        let declared = declarations.get_or_insert_with(|| locals.iter().enumerate()
                            .map(|(i, name)| (name.as_str(), i)).collect::<HashMap<_,_>>());
                        for node in src.descendants(body.node) {
                            let reference = Ref {node, ..body};
                            self.step(reference, depth + 1)?;
                            if src.node(node).kind == "Ident"
                                && declared.get(src.text(node))
                                    .is_some_and(|&i| i >= visible && !hidden.contains_key(&i)) {
                                return Err(self.gap(reference, "A later binding may hide the name used in this deferred statement."));
                            }
                        }
                    }
                    if allocator != exit_allocator {
                        return Err(self.gap(site, "The ambient allocator changed before the deferred statement ran."));
                    }
                    self.arenas.ambient = allocator;
                    self.record(site, "Run the deferred statement with its current bindings.");
                    if !matches!(self.block(body, frame, depth + 1)?, Flow::Next) {
                        return Err(self.gap(site, "Control cannot escape a deferred statement in the execution proof."));
                    }
                    self.coverage.checked(site);
                    continue;
                }
            };
            self.arenas.ambient = allocator;
            let val = frame.get(&name).copied();
            match (original, val) {
                (Value::Fixed(id), Some(Value::Fixed(other))) if id == other && exit_allocator == allocator => {
                    let call = self.field(self.field(site, "stmt")?, "expr")?;
                    let view = Value::Slice { id, start: 0, len: self.allocations[id].len };
                    self.release(call, view)?;
                }
                (Value::Pointer(id), Some(Value::Pointer(other))) if id == other && exit_allocator == allocator => {
                    let call = self.role(site, "stmt").and_then(|s| self.role(s, "expr")).unwrap_or(site);
                    self.free_record(call, original)?;
                    self.coverage.checked(call);
                }
                (Value::Buffer{..},Some(current @ Value::Buffer{..}))=>{
                    self.release(site,current)?;
                }
                (Value::OwnedText(id),Some(Value::OwnedText(other))) if id==other=>{
                    self.release(site,Value::OwnedText(id))?;
                }
                (Value::Set(id), Some(Value::Set(other))) if id == other => {
                    self.release_set(site, id)?;
                }
                (Value::Map(id), Some(Value::Map(other))) if id == other => {
                    self.release_map(site, id)?;
                    if let Some(call) = self.role(site, "stmt").and_then(|s| self.role(s, "expr")) {
                        self.coverage.checked(call);
                    }
                }
                (Value::Arena(id), Some(Value::Arena(other))) if id==other => self.end_arena(site,id,true)?,
                // Both scoped slices and defer delete(name) read the final
                // header in the original scope. Keep the registered
                // allocator and recheck extent, lifetime and allocator at exit.
                (Value::Slice { .. } | Value::EmptyRow,
                 Some(current @ (Value::Slice { .. } | Value::EmptyRow))) => {
                    self.release(site, current)?;
                }
                _ => {
                    return Err(self.gap(
                        site,
                        "A deferred owner changed before scope exit; the identity of its cleanup requires review.",
                    ))
                }
            }
        }
        for id in literal_backings {
            self.allocations[id].freed = true;
            self.record(at, format!("End the scope of slice literal storage {}.", id + 1));
        }
        for (i, name) in locals.into_iter().enumerate() {
            // A shadowed outer value has already been restored. End the
            // inner storage only after every deferred use through an alias.
            match hidden.remove(&i).or_else(|| frame.remove(&name)) {
                Some(Value::LocalRecord(id))=>self.expire_local(id),
                Some(Value::Fixed(id))=>{
                    self.allocations[id].freed=true;
                    self.record(at,format!("End the scope of local array '{name}' (storage {}).",id+1));
                }
                Some(Value::IntLocal(id))=>self.end_integer(id),
                Some(Value::CallbackTable(owner))=>self.callbacks.expire(owner),
                _=>{}
            }
        }
        self.arenas.ambient = inherited;
        Ok(flow)
    }

    // Resolve only total, side-effect-free places. An unexamined sibling
    // could otherwise invalidate an early conclusion about a trap or read.
    fn stable_place(&mut self, at: Ref, frame: &Frame, depth: usize) -> Result<(Place, Value)> {
        self.step(at, depth)?;
        let unresolved = |this: &Self| this.gap(at,
            "This simultaneous assignment needs a stable local, field or known in-bounds slot. Evaluate computed operands separately.");
        let result = match self.kind(at) {
            "Ident" => {
                let name = self.text(at);
                let value = *frame.get(name).ok_or_else(|| unresolved(self))?;
                (Place::Local(name.to_owned()), value)
            }
            "Selector" => {
                let base = self.field(at, "expr")?;
                if !(self.kind(base) == "Ident" && matches!(frame.get(self.text(base)),
                    Some(Value::LocalRecord(id) | Value::Pointer(Some(id))) if self.record_live(*id)))
                    && self.record_slot(base, frame).is_none() {
                    return Err(unresolved(self));
                }
                let (id, name) = self.record_place(at, frame, depth + 1)?;
                let value = self.read_record(id, &name);
                (Place::Field(id, name), value)
            }
            "Index" => {
                let base = self.field(at, "expr")?;
                let slot = self.stable_slot(at, frame).ok_or_else(|| unresolved(self))?;
                if let Some(id) = self.table_binding(base, frame) {
                    if !self.callbacks.live(id.owner) { return Err(unresolved(self)); }
                    let place = Place::Table(id.owner, id.start + slot);
                    return Ok((place, self.read_table(at, id, frame, depth)?));
                }
                let (id, index) = match frame.get(self.text(base)) {
                    Some(Value::Fixed(id)) => (*id, slot),
                    Some(Value::Slice { id, start, .. }) => (*id, start + slot),
                    _ => return Err(unresolved(self)),
                };
                if self.allocations[id].elements != values::Elements::Slices || self.released(id) {
                    return Err(unresolved(self));
                }
                (Place::Row(id, index), self.element_value(at, id, index)?)
            }
            _ => return Err(unresolved(self)),
        };
        self.coverage.checked(at);
        Ok(result)
    }

    fn parallel_store(
        &mut self, lhs: &[Ref], rhs: &[Ref], frame: &mut Frame, depth: usize,
    ) -> Result<()> {
        if self.parallel_integers(lhs, rhs, frame, depth)? { return Ok(()); }
        let mut destinations = HashSet::new();
        let mut writes = Vec::new();
        let mut trapped = false;
        // Resolve *all* inputs and destinations against the original frame.
        // Copies and rotations need the same snapshot semantics as a swap.
        for (&dest, &src) in lhs.iter().zip(rhs) {
            let (place, old) = self.stable_place(dest, frame, depth)?;
            let value = if matches!(old, Value::Callback(_)) && self.kind(src) == "Ident" {
                self.step(src, depth)?;
                let target = self.callback_value(src, frame, depth + 1)?;
                self.coverage.checked(src);
                Value::Callback(target)
            } else if self.direct_view(src, frame) {
                match self.expr(src, frame, depth) {
                    // Still check that all siblings are effect-free.
                    Err(Stop::Trap(_)) => { trapped = true; continue; }
                    result => result?,
                }
            } else {
                self.stable_place(src, frame, depth)?.1
            };
            if !destinations.insert(place.clone()) {
                return Err(self.gap(dest, "Two simultaneous writes refer to the same slot. Use distinct destinations."));
            }
            match (old, value) {
                (Value::Slice { .. } | Value::EmptyRow, Value::Slice { .. } | Value::EmptyRow)
                | (Value::Callback(_), Value::Callback(_)) => {}
                _ => return Err(self.gap(src, "These simultaneous stores need a separate value or conversion proof.")),
            }
            writes.push((dest, place, value));
        }
        if trapped { return Err(Stop::Trap(None)); }
        let mut tables = BTreeMap::new();
        for (dest, place, value) in writes {
            match place {
                Place::Local(name) => { frame.insert(name, value); }
                Place::Field(id, name) => self.write_record(dest, id, name, value)?,
                Place::Row(id, index) => {
                    self.require_writable(dest, id)?;
                    self.allocations[id].entries.insert(index, value);
                }
                Place::Table(id, index) => {
                    let Value::Callback(target) = value else {
                        return Err(self.gap(dest, "Expected a callback table entry."));
                    };
                    let (_, edits) = tables.entry(id).or_insert_with(|| (dest, Vec::new()));
                    edits.push((index, target));
                }
            }
        }
        for (id, (site, edits)) in tables {
            self.replace_callbacks(site, id, edits, depth)?;
        }
        Ok(())
    }

    // A row header may be copied. The inner allocation and the outer
    // header array keep independent identities and arena generations.
    fn unalias(&mut self, mut ty: Ref, mut depth: usize) -> Result<Ref> {
        while let Some(next) = values::constant(self.r, ty) {
            depth += 1;
            self.step(ty, depth)?;
            ty = next;
        }
        Ok(ty)
    }
    fn flat_elements(&mut self, ty: Ref, depth: usize) -> Result<Option<values::Elements>> {
        if self.kind(ty) != "ArrayType" || !self.s(ty).node(ty.node).op.is_empty() {
            return Ok(None);
        }
        let elem = self.unalias(self.field(ty, "elem")?, depth + 1)?;
        Ok(if self.r.native_builtin(elem, "int") {
            Some(values::Elements::Integers)
        } else if self.role(ty, "len").is_none()
            && (self.r.native_builtin(elem, "u8") || self.r.native_builtin(elem, "byte"))
        {
            Some(values::Elements::Bytes)
        } else if values::number(self.r, elem) {
            Some(values::Elements::Plain)
        } else { None })
    }
    fn slice_rows(&mut self, mut t: Ref, depth: usize) -> Result<values::Elements> {
        for n in 0..=80 {
            self.step(t, depth + n)?;
            if let Some(rows) = super::values::slice_rows(self.r, t) {
                return Ok(rows);
            }
            if self.role(t, "len").is_none() {
                if let Some(elements) = self.flat_elements(t, depth + n)? {
                    return Ok(elements);
                }
            }
            if let Some(def) = super::values::constant(self.r, t) {
                t = def;
            } else {
                break;
            }
        }
        Err(self.gap(
            t,
            "The allocation element type needs a separate ownership and initialization proof. Check which elements own storage and where each is released.",
        ))
    }
    fn released(&self, id: usize) -> bool {
        self.allocations[id].freed
            || self.allocations[id]
                .region
                .is_some_and(|r| !self.arenas.valid(r))
    }
    fn ended(&self, a: Ref, id: usize) -> Stop {
        Stop::Violation(Event::at(
            self.r,
            a,
            if self.allocations[id].local {
                format!("Access through a view after local array {} left scope.", id + 1)
            } else {
                format!("Use of allocation {} after its release.", id + 1)
            },
        ))
    }
    fn live(&self, a: Ref, id: usize) -> Result<()> {
        if self.released(id) { Err(self.ended(a, id)) } else { Ok(()) }
    }
    fn reject_local_release(&self, a: Ref, len: usize) -> Result<()> {
        if len == 0 || self.arenas.ambient.is_some() {
            return Err(self.gap(a,"Releasing this local view requires a separate allocator contract."));
        }
        Err(Stop::Violation(Event::at(self.r,a,
            "Cannot delete a view of a local array. The array's scope owns its storage.")))
    }
    fn release(&mut self, a: Ref, value: Value) -> Result<()> {
        if let Value::Buffer{id,cap,..}=value {
            if self.arenas.ambient.is_some() || cap!=self.allocations[id].len {
                return Err(self.gap(a,"The deallocation requires the current buffer header."));
            }
            if cap==0{return Ok(());}
            self.live(a,id)?;
            self.allocations[id].freed=true;
            self.record(a,format!("Release dynamic buffer {}.",id+1));
            return Ok(());
        }
        if let Value::OwnedText(id)=value {
            if self.arenas.ambient.is_some(){return Err(self.gap(a,"String cleanup requires the allocating context."));}
            if self.texts[id].1 {return Err(Stop::Violation(Event::at(self.r,a,"Formatted string released twice.")));}
            self.texts[id].1=true;
            self.record(a,format!("Release string storage {}.",id+1));
            return Ok(());
        }
        if let Value::Set(id) = value { return self.release_set(a, id); }
        if matches!(value,Value::EmptyRow) {return Ok(());}
        if let Value::CallbackWindow(view) = value {
            return self.reject_local_release(a, view.len);
        }
        let Value::Slice { id, start, len } = value else {
            return Err(self.gap(a, "Cannot identify the allocation passed to cleanup."));
        };
        if self.buffers.contains(&id) {
            return Err(self.gap(a,"Release the dynamic buffer through its owner, not a slice."));
        }
        if self.is_static_backing(id) {
            return Err(Stop::Violation(Event::at(self.r, a,
                "Cannot delete a view of static slice data. Its backing belongs to the program.")));
        }
        if self.allocations[id].local {
            return self.reject_local_release(a, len);
        }
        if self.allocations[id].region.is_some() || self.arenas.ambient.is_some() {
            return Err(self.gap(
                a,
                "Individual release needs a matching allocator that supports freeing this buffer.",
            ));
        }
        if self.allocations[id].len == 0 {
            return Ok(());
        }
        let whole = start == 0 && len == self.allocations[id].len;
        match access::check(Op::Release, whole, !self.allocations[id].freed) {
            Decision::Allow => {}
            Decision::Reject => return Err(Stop::Violation(Event::at(
                self.r,
                a,
                format!("Allocation {} is released a second time.", id + 1),
            ))),
            Decision::Unknown | Decision::Trap => return Err(self.gap(
                a,
                "A partial view reaches delete. Release the original owning buffer once, after its last view is used.",
            )),
        }
        self.allocations[id].freed = true;
        self.record(a, format!("Release allocation {}.", id + 1));
        Ok(())
    }
    fn condition(&mut self, value: Value, a: Ref) -> Result<bool> {
        match value {
            Value::Bool(b) => Ok(b),
            Value::UnknownBool => {
                // Both successors must be checked, but a hypothetical choice
                // cannot establish that a later fault is reachable.
                self.feasibility_gap.get_or_insert_with(|| Event::at(self.r, a,
                    "Vet cannot establish which branch this value selects."));
                self.decisions.next().ok_or(Stop::Branch(a))
            }
            _ => Err(self.gap(a, "The branch condition has no established boolean value.")),
        }
    }
    fn integer(&mut self, a: Ref, frame: &Frame, depth: usize) -> Result<i32> {
        match self.expr(a, frame, depth)? {
            Value::Int(n) => Ok(n),
            _ => Err(self.gap(a, "The integer value needed for this path is unknown.")),
        }
    }
    // Only syntax with no calls, stores or indirect reads. Expression
    // evaluation still checks each node and charges the normal step budget.
    fn simple_bound(&self, mut at: Ref) -> bool {
        for _ in 0..=MAX_DEPTH {
            match self.kind(at) {
                "Literal" | "Ident" => return true,
                "Unary" if matches!(self.s(at).node(at.node).op.as_str(), "+" | "-") => {}
                "Paren" => {}
                _ => return false,
            }
            let Some(inner) = self.role(at, "expr") else { return false };
            at = inner;
        }
        false
    }
    // Validate the whole initializer before evaluating its first view.
    // A bounds trap must never hide an unexamined sibling's effects.
    fn check_view_operands(
        &mut self, elems: &[Ref], frame: &Frame, depth: usize,
    ) -> Result<()> {
        let mut computed = false;
        let mut direct = false;
        for &elem in elems {
            let rhs = if self.kind(elem) == "FieldValue" {
                self.field(elem, "value")?
            } else {
                elem
            };
            if matches!(self.kind(rhs), "Ident" | "Literal") && self.inert_argument(rhs, frame) {
                continue;
            }
            if !computed && self.direct_view(rhs, frame) {
                direct = true;
                continue;
            }
            if direct || computed || !self.stable_view(rhs, frame, depth + 1)? {
                return Err(self.gap(rhs, "This initializer needs a separate evaluation-order proof."));
            }
            computed = true;
        }
        Ok(())
    }
    fn stable_view(&mut self, at: Ref, frame: &Frame, depth: usize) -> Result<bool> {
        if self.kind(at) != "Slice" || ["low","high"].iter().any(|role|
            self.role(at,role).is_some_and(|bound| !self.simple_bound(bound))) {
            return Ok(false);
        }
        let base = self.field(at, "expr")?;
        Ok(self.kind(base) == "Ident" ||
            (self.kind(base) == "Index" && self.known_slot(base, frame)) ||
            self.graph_operand(base, frame, depth + 1)?)
    }
    // Only sequence offsets use the end-relative convention. Map keys are
    // ordinary integers. A slice endpoint may equal len, a subscript may not.
    fn sequence_offset(&self, at: Ref, n: i32, len: usize) -> Result<usize> {
        if n < 0 && !self.odin_bounds && !self.s(at).uses_odin_bounds() {
            return len.checked_sub(n.unsigned_abs() as usize).ok_or(Stop::Trap(Some(at)));
        }
        usize::try_from(n).map_err(|_| Stop::Trap(Some(at)))
    }
    fn index(&mut self, a: Ref, frame: &Frame, depth: usize) -> Result<Option<(usize, usize)>> {
        let receiver = self.field(a, "expr")?;
        let subscript = self.field(a, "index")?;
        if !matches!(self.kind(receiver), "Literal" | "Ident") && !self.simple_bound(subscript)
        {
            return Err(self.gap(
                a,
                "The indexed receiver and subscript are both computed. Their memory effects require an evaluation-order proof.",
            ));
        }
        let val = self.sequence_value(receiver, frame, depth + 1)?;
        let n = self.integer(self.field(a, "index")?, frame, depth + 1)?;
        if n < 0 && matches!(val,Value::HeaderBorrow{..}) {
            return Err(self.gap(a,"A negative subscript through a header pointer needs a separate bounds proof."));
        }
        let (id, start, len) = match val {
            Value::Slice { id, start, len } | Value::HeaderBorrow { id, start, len } => {
                (id, start, len)
            }
            Value::EmptyRow => return Err(Stop::Trap(Some(a))),
            Value::GrowingRow(id) => {
                if n < 0 {
                    return Err(self.gap(a, "A negative index needs the exact length of the growing row."));
                }
                if n as usize >= self.growing_rows[id].maximum {
                    return Err(Stop::Trap(Some(a)));
                }
                self.row_live(a, id)?;
                // A shorter actual row stops at the bounds check. On a
                // continuing path the value is unknown and the backing live.
                self.feasibility_gap.get_or_insert_with(|| {
                    Event::at(
                        self.r,
                        a,
                        "Reaching this index depends on earlier row allocations succeeding.",
                    )
                    .with_context(
                        self.r,
                        self.r.sources[a.file].text(a.node),
                        &self.calls,
                        self.detailed,
                    )
                });
                return Ok(None);
            }
            _ => return Err(self.gap(a, "The backing storage of this indexed value is unknown.")),
        };
        let n = self.sequence_offset(a, n, len)?;
        match access::check(Op::Access, n < len, !self.released(id)) {
            Decision::Allow => Ok(Some((id, start + n))),
            Decision::Trap => Err(Stop::Trap(Some(a))),
            Decision::Reject => Err(self.ended(a, id)),
            Decision::Unknown => Err(self.gap(a, "The indexed view needs a live backing allocation.")),
        }
    }
    fn expr(&mut self, a: Ref, frame: &Frame, depth: usize) -> Result<Value> {
        let result = self.expr_proof(a, frame, depth);
        if result.is_ok() { self.coverage.checked(a); }
        result
    }
    fn expr_proof(&mut self, a: Ref, frame: &Frame, depth: usize) -> Result<Value> {
        self.step(a, depth)?;
        match self.kind(a) {
            "Literal" if self.s(a).node(a.node).op == "integer" => {
                let spelling = self.text(a);
                let number = if spelling.contains('_') {
                    spelling.replace('_', "").parse::<i32>()
                } else { spelling.parse::<i32>() };
                number.map(Value::Int).map_err(|_| {
                    self.gap(
                        a,
                        "The integer literal exceeds the supported concrete range or spelling.",
                    )
                })
            }
            "Literal" if self.s(a).node(a.node).op == "float" => Ok(Value::PlainScalar),
            "Literal" if self.s(a).node(a.node).op == "string" => Ok(Value::Text),
            "ImplicitSelector" => Ok(Value::Tag(a)),
            "Selector" if self.r.library_member(a, "core:os").as_deref() == Some("args") => Ok(Value::Arguments),
            "Ident" => {
                if let Some(v) = frame.get(self.text(a)) {
                    if let Value::ElementSlot(id, index) = *v {
                        return self.element_value(a, id, index);
                    }
                    if let Value::IntLocal(id)=v {return self.local_read(a,*id);}
                    if matches!(v,Value::Fixed(_)) {return Err(self.gap(a,"This array value needs a separate copy and storage proof."));}
                    if matches!(v,Value::Map(_)) {return Err(self.gap(a,"Copying the map header needs a proof that the copies stay consistent across growth and removal."));}
                    if matches!(v,Value::Arena(_)|Value::LocalRecord(_)|Value::Declaration) {return Err(self.gap(a,"Copying this record by value needs a distinct storage and alias proof."));}
                    return Ok(*v);
                }
                if !self.folded.is_empty() {
                    if let Some(v) = values::constant(self.r, a).and_then(|v| self.folded.get(&v)) {
                        return Ok(match *v {
                            values::Scalar::Int(n) => Value::Int(n),
                            values::Scalar::Bool(b) => Value::Bool(b),
                            values::Scalar::Text => Value::Text,
                            values::Scalar::Record(_) | values::Scalar::OwnedSequence | values::Scalar::OwnedString | values::Scalar::InlineArray | values::Scalar::OpaqueNumber | values::Scalar::Big => {
                                return Err(self.gap(a, "This constant needs a structural proof of its storage."));
                            }
                        });
                    }
                }
                if let Some(body)=self.named_callback(a,depth+1)? {return Ok(Value::Callback(Target::Body(body)));}
                if let Some(id)=self.table_source(a,frame,depth+1)? {return Ok(Value::CallbackTable(id.owner));}
                if self.r.native_builtin(a,"nil") {return Ok(Value::Pointer(None));}
                for (name, v) in [("true", true), ("false", false)] {
                    if self.r.native_builtin(a, name) {
                        return Ok(Value::Bool(v));
                    }
                }
                if !self.literal_aggregates.is_empty()
                    && self
                        .r
                        .symbol(a)
                        .is_some_and(|id| self.literal_aggregates.contains(&self.r.symbols[id].reference))
                {
                    return Ok(Value::PlainAggregate);
                }
                Err(self.gap(
                    a,
                    format!("Cannot establish the value or storage of '{}'.", self.text(a)),
                ))
            }
            "OrElse" if self.read_only => Err(self.gap(a,"This fallback has not been proved read-only.")),
            "OrElse" => {
                if self.arena_init(a,frame)? {return Ok(Value::Unit);}
                let fallback=self.field(a,"y")?;
                if self.kind(fallback)=="Call" && self.role(fallback,"callee").is_some_and(|c|self.r.native_builtin(c,"panic"))
                    && matches!(self.s(a).group(fallback.node,"args"),[arg] if self.s(a).node(*arg).kind=="Literal" && self.s(a).node(*arg).op=="string") {
                    return self.checked_allocation(a, self.field(a, "x")?, frame, depth + 1);
                }
                Err(self.gap(a,"The failure branch needs an allocator or optional-result contract."))
            }
            "OrPanic" if self.read_only => Err(self.gap(a,"Allocation in a computed argument needs an evaluation-order proof.")),
            "OrPanic" => {
                if self.arena_init(a, frame)? { Ok(Value::Unit) }
                else { self.checked_allocation(a, self.field(a, "expr")?, frame, depth + 1) }
            }
            "Compound" => {
                if let Some(table)=self.callback_literal(a,frame,depth+1)? {return Ok(table);}
                if !self.s(a).node(a.node).parent.is_some_and(|p|self.s(a).node(p).kind=="Declaration") {
                    return Err(self.gap(a,"This temporary record requires a separate storage-lifetime proof."));
                }
                let Some(ty)=self.role(a,"type") else {
                    return Err(self.gap(a,"Vet needs the inferred type and storage of this literal."));
                };
                if self.kind(ty) == "SetType" {return self.literal_set(a,ty,frame,depth+1);}
                if matches!(self.kind(ty),"ArrayType"|"DynamicArrayType") {
                    return Err(self.gap(a,"Vet needs the backing storage and element values of this sequence literal."));
                }
                self.record_initializer(a, ty, frame, depth)
            }
            "Selector" => {
                let (id,name)=self.record_place(a,frame,depth+1)?;
                match self.read_record(id,&name) {
                    Value::Fixed(_) | Value::RecordArrayType(_) => Err(self.gap(a,"This inline field needs a copy or a known index.")),
                    v => Ok(v),
                }
            }
            "Deref" => {
                let ptr=self.expr(self.field(a,"expr")?,frame,depth+1)?;
                match ptr {
                    Value::IntAddress(id)=>self.local_read(a,id),
                    Value::MapSlot(slot)=>self.read_slot(a,slot),
                    Value::Pointer(_) => self.load_cell(a, ptr),
                    Value::HeaderBorrow{id,start,len}=>Ok(Value::Slice{id,start,len}),
                    _=>Err(self.gap(a,"This dereference needs a live storage and pointee proof.")),
                }
            }
            "Ternary" => {
                let c=self.field(a,"cond")?;
                let v=self.expr(c,frame,depth+1)?;
                let taken=self.condition(v,c)?;
                self.expr(self.field(a,if taken {"x"} else {"y"})?,frame,depth+1)
            }
            "Unary" if self.s(a).node(a.node).op=="&" => {
                let e=self.field(a,"expr")?;
                if let Some(id)=self.map_index(e,frame) {return self.map_slot(e,id,frame,depth+1);}
                if self.kind(e)=="Ident" {
                    if let Some(Value::IntLocal(id))=frame.get(self.text(e)) {return Ok(Value::IntAddress(*id));}
                    if let Some(Value::LocalRecord(id))=frame.get(self.text(e)) {return Ok(Value::Pointer(Some(*id)));}
                }
                Err(self.gap(a,"The address needs a distinct storage-lifetime proof."))
            }
            "Literal" if self.s(a).node(a.node).op=="rune" => {
                match self.text(a).as_bytes() {
                    [b'\'',c,b'\''] if c.is_ascii() => Ok(Value::Int(*c as i32)),
                    _=>Err(self.gap(a,"This rune literal needs an exact value proof.")),
                }
            }
            "Runtime" if self.s(a).thor => self.expr(self.field(a, "expr")?, frame, depth + 1),
            "Paren" => self.expr(self.field(a, "expr")?, frame, depth + 1),
            "Unary" if matches!(self.s(a).node(a.node).op.as_str(), "+" | "-") => {
                let n = self.integer(self.field(a, "expr")?, frame, depth + 1)?;
                if self.s(a).node(a.node).op == "+" { return Ok(Value::Int(n)); }
                n.checked_neg().map(Value::Int).ok_or_else(|| self.gap(a,
                    "Integer negation exceeds the concrete proof's numeric range."))
            }
            "SwitchExpr" => self.switch_value(a, frame, depth + 1),
            "Unary" if self.s(a).node(a.node).op=="!" => {
                let e=self.field(a,"expr")?;let v=self.expr(e,frame,depth+1)?;Ok(Value::Bool(!self.condition(v,e)?))
            }
            "Binary" => {
                let lhs = self.field(a, "left")?;
                let rhs = self.field(a, "right")?;
                if !self.sets.is_empty() && matches!(self.s(a).node(a.node).op.as_str(),"|"|"-"|"~"|"&")
                    && matches!(self.kind(lhs),"Ident"|"Compound") && matches!(self.kind(rhs),"Ident"|"Compound")
                    && [lhs,rhs].iter().any(|&v|self.kind(v)=="Ident"&&matches!(frame.get(self.text(v)), Some(Value::Set(_)))) {
                    let mut side=|v| {
                        if self.kind(v)=="Compound" && !self.list(v,"elems").iter().all(|&k|self.kind(k)=="Literal"){
                            return Err(self.gap(v,"The second table requires a proof for its key expressions."));
                        }
                        let value=if let Some(ty)=self.role(v,"type").filter(|&t|self.kind(v)=="Compound"&&self.kind(t)=="SetType"){
                            self.literal_set(v,ty,frame,depth+1)?
                        }else{self.expr(v,frame,depth+1)?};
                        let Value::Set(id)=value else {return Err(self.gap(v,"Expected a set value."));};
                        Ok(id)
                    };
                    let left=side(lhs)?;
                    let right=side(rhs)?;
                    return self.copy_table(a,left,Some(right),depth+1);
                }
                if matches!(self.s(a).node(a.node).op.as_str(), "in" | "not_in") {
                    if !self.sets.is_empty() && self.kind(rhs) == "Ident" {
                        if let Some(&Value::Set(id)) = frame.get(self.text(rhs)) {
                            return self.set_lookup(a,lhs,id,depth+1);
                        }
                    }
                    if let Some(id) = self.map_binding(rhs, frame) {
                        return self.map_contains(a, id, lhs, frame, depth + 1);
                    }
                }
                let op = self.r.sources[a.file].node(a.node).op.as_str();
                let (left, right) = if matches!(op, "&&" | "||") {
                    let left = self.expr(lhs, frame, depth + 1)?;
                    let taken = self.condition(left, lhs)?;
                    if taken == (op == "||") {
                        return Ok(Value::Bool(taken));
                    }
                    (Value::Bool(taken), self.expr(rhs, frame, depth + 1)?)
                } else if self.integer_slot(lhs, frame) && self.integer_slot(rhs, frame) {
                    self.integer_reads(a, lhs, rhs, frame, depth + 1)?
                } else {
                    if ![lhs, rhs].iter().any(|t| self.kind(*t) == "Literal"
                        || self.kind(*t) == "Ident" && self.inert_argument(*t, frame))
                        && !(matches!(op, "==" | "!=")
                            && self.graph_operand(lhs,frame,depth+1)? && self.graph_operand(rhs,frame,depth+1)?)
                    {
                        return Err(self.gap(
                            a,
                            "Both operands are computed; their effects and evaluation order require an independent proof.",
                        ));
                    }
                    (self.expr(lhs, frame, depth + 1)?, self.expr(rhs, frame, depth + 1)?)
                };
                // A byte fixes the width of an adjacent untyped literal. Do
                // not coerce a computed integer or reuse comparison widening.
                if op == "+" {
                    let pair = match (left, right) {
                        (Value::Byte(Some(x)), Value::Byte(Some(y))) => Some((x,y)),
                        (Value::Byte(Some(x)), Value::Int(n)) if self.kind(rhs) == "Literal" =>
                            u8::try_from(n).ok().map(|y| (x,y)),
                        (Value::Int(n), Value::Byte(Some(y))) if self.kind(lhs) == "Literal" =>
                            u8::try_from(n).ok().map(|x| (x,y)),
                        _ => None,
                    };
                    if let Some((x,y)) = pair {
                        return Ok(Value::Byte(Some(x.wrapping_add(y))));
                    }
                }
                let (left, right) = if matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=") {
                    (left.comparison_operand(), right.comparison_operand())
                } else {
                    (left, right)
                };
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
                            "/" => x.checked_div(y),
                            "%" => x.checked_rem(y),
                            "**" if (0..=31).contains(&y) && self.r.sources[a.file].thor
                                => {self.uses_runtime=true; x.checked_pow(y as u32)},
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
                    (Value::Callback(Target::Unknown(_)),Value::Pointer(None))|(Value::Pointer(None),Value::Callback(Target::Unknown(_))) =>
                        Err(self.gap(a,"Vet cannot establish whether the unresolved callback is nil.")),
                    (Value::Callback(t),Value::Pointer(None))|(Value::Pointer(None),Value::Callback(t)) if matches!(op,"=="|"!=") =>
                        Ok(Value::Bool(matches!(t,Target::Nil)==(op=="=="))),
                    (Value::IntAddress(_),Value::Pointer(None))|(Value::Pointer(None),Value::IntAddress(_)) if matches!(op,"=="|"!=") => Ok(Value::Bool(op=="!=")),
                    (Value::MapSlot(_),Value::Pointer(None))|(Value::Pointer(None),Value::MapSlot(_)) if matches!(op,"=="|"!=") => Ok(Value::Bool(op=="!=")),
                    (Value::Pointer(x),Value::Pointer(y)) if (x.is_none() || y.is_none()) && matches!(op,"=="|"!=") => Ok(Value::Bool((x==y)==(op=="=="))),
                    (Value::Pointer(Some(x)),Value::Pointer(Some(y))) if matches!(op,"=="|"!=") => {
                        if !self.record_live(x) || !self.record_live(y) {
                            return Err(self.gap(a, "Comparing addresses after release requires a proof about address reuse."));
                        }
                        Ok(Value::Bool((x==y)==(op=="==")))
                    }
                    (Value::Bool(x), Value::Bool(y)) => match op {
                        "==" => Ok(Value::Bool(x == y)),
                        "!=" => Ok(Value::Bool(x != y)),
                        "&&" => Ok(Value::Bool(x && y)),
                        "||" => Ok(Value::Bool(x || y)),
                        _ => Err(self.gap(a, "Unsupported boolean operation.")),
                    },
                    (Value::Int(_) | Value::UnknownInt, Value::Int(_) | Value::UnknownInt)
                        if op=="+" => Ok(Value::UnknownInt),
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
                    .with_context(
                        self.r,
                        self.r.sources[a.file].text(a.node),
                        &self.calls,
                        self.detailed,
                    )
                });
                Ok(if self.kind(a) == "Index" {
                    Value::Text
                } else {
                    Value::Arguments
                })
            }
            "Index" => {
                if let Some(id)=self.table_source(self.field(a,"expr")?,frame,depth+1)? {
                    return self.read_table(a,id,frame,depth+1);
                }
                if let Some(id)=self.map_index(a,frame) {return Ok(self.map_lookup(a,id,frame,depth+1)?.0);}
                if !self.maps.is_empty() {
                    if let Some(value) = self.snapshot_lookup(a,frame,depth+1)? { return Ok(value); }
                }
                let Some((id,n))=self.index(a,frame,depth+1)? else {return Ok(Value::UnknownInt);};
                self.element_value(a, id, n)
            }
            "Slice" => {
                for role in ["low", "high"] {
                    if let Some(bound) = self.role(a, role) {
                        if !self.simple_bound(bound) {
                            return Err(self.gap(
                                bound,
                                "This computed slice endpoint requires a value and evaluation-order proof.",
                            ));
                        }
                    }
                }
                let receiver = self.field(a, "expr")?;
                let base = self.sequence_value(receiver, frame, depth + 1)?;
                if matches!(base, Value::CallbackTable(_)) && (self.kind(receiver) != "Ident"
                    || !frame.contains_key(self.text(receiver))
                    || !self.r.symbol(receiver).is_some_and(|i| {
                        let binding = &self.r.symbols[i];
                        !binding.parameter && (!binding.constant || binding.immutable)
                    })) {
                    return Err(self.gap(a, "A callback slice needs an addressable local backing array."));
                }
                let table = self.callbacks.window(base);
                if let Value::GrowingRow(id)=base {
                    if self.role(a,"low").is_none() && self.role(a,"high").is_none() {self.row_live(a,id)?;return Ok(base);}
                }
                let len = match (base, table) {
                    (Value::Slice { len, .. }, _) => len,
                    (_, Some(view)) => view.len,
                    (Value::EmptyRow, _) => 0,
                    _ => return Err(self.gap(a, "The sliced backing allocation is unknown.")),
                };
                let lo = match self.role(a, "low") {
                    Some(t) => {
                        let n = self.integer(t, frame, depth + 1)?;
                        self.sequence_offset(a, n, len)?
                    }
                    None => 0,
                };
                let hi = match self.role(a, "high") {
                    Some(t) => {
                        let n = self.integer(t, frame, depth + 1)?;
                        self.sequence_offset(a, n, len)?
                    }
                    None => len,
                };
                if self.text(a).contains("..") {
                    return Err(self.gap(a, "The slice bounds require a separate lowering proof."));
                }
                // Slicing a copied dynamic header projects its original identity.
                // The first access, not the bounds/offset calculation, reads bytes.
                let live = !matches!(&base, Value::Slice { id, .. } if self.released(*id) && !self.relocated.contains(id))
                    && table.is_none_or(|v| self.callbacks.live(v.owner));
                match access::check(Op::Project, lo <= hi && hi <= len, live) {
                    Decision::Allow => {}
                    Decision::Trap => return Err(Stop::Trap(Some(a))),
                    Decision::Unknown | Decision::Reject => return Err(self.gap(
                        a,
                        "A view is formed after cleanup. Form and use all views before releasing the owner.",
                    )),
                }
                if let Some(v) = table {
                    return Ok(Value::CallbackWindow(callbacks::Window {
                        owner: v.owner, start: v.start + lo, len: hi - lo,
                    }));
                }
                let Value::Slice { id, start, .. } = base else { return Ok(base) };
                Ok(Value::Slice {
                    id,
                    start: start + lo,
                    len: hi - lo,
                })
            }
            "Call" => self.call(a, frame, depth + 1),
            kind => Err(self.gap(
                a,
                format!("{kind}: the expression's memory effects or value are outside the checked execution model."),
            )),
        }
    }
    // Describe only values already in the frame. A computed sibling argument
    // could release or replace a buffer before the call, so never execute or
    // infer through it to manufacture a liveness fact.
    fn argument_state(&self, args: &[Ref], frame: &Frame) -> Option<String> {
        let mut observed = None;
        for &arg in args {
            let name = match self.kind(arg) {
                "Literal" => continue,
                "Ident" => arg,
                "Call"
                    if self
                        .role(arg, "callee")
                        .is_some_and(|p| self.r.native_builtin(p, "len")) =>
                {
                    let [n] = self.s(arg).group(arg.node, "args") else {
                        return None;
                    };
                    if self.s(arg).node(*n).kind != "Ident" {
                        return None;
                    }
                    continue;
                }
                "Unary" if self.s(arg).node(arg.node).op == "&" => {
                    let idx = self.role(arg, "expr")?;
                    if self.kind(idx) != "Index" || self.text(self.role(idx, "index")?) != "0" {
                        return None;
                    }
                    let base = self.role(idx, "expr")?;
                    let Value::Slice { id, len, .. } = frame.get(self.text(base))? else {
                        return None;
                    };
                    if self.kind(base) != "Ident" || *len == 0 || self.released(*id) {
                        return None;
                    }
                    base
                }
                _ => return None,
            };
            if let Some(Value::Slice { id, len, .. }) = frame.get(self.text(name)) {
                observed.get_or_insert((name, *id, *len));
            }
        }
        let (name, id, len) = observed?;
        let name = self.text(name);
        Some(if self.released(id) {
            format!("On this path, '{name}' refers to released storage.")
        } else {
            format!("On this path, '{name}' is a live slice of {len} elements.")
        })
    }

    fn make_slice(
        &mut self, a: Ref, args: &[Ref], frame: &Frame, depth: usize, failure_panics: bool,
    ) -> Result<Value> {
        let ty=args[0];
        let specialized_int=self.output_frames.last().is_some_and(|(owner,_,bindings)|
            Some(owner)==self.calls.last() && self.kind(ty)=="ArrayType" &&
            self.s(ty).node(ty.node).op.is_empty() && self.role(ty,"len").is_none() &&
            self.role(ty,"elem").is_some_and(|elem| matches!(self.r.bound_type(elem,bindings),
                Some(crate::semantics::Type::Scalar{name,..}) if name=="int")));
        let elements = if specialized_int {values::Elements::Integers}
        else if self.kind(ty) == "ArrayType" && self.s(ty).node(ty.node).op.is_empty()
            && self.role(ty, "len").is_none()
            && self.role(ty, "elem").is_some_and(|t| self.kind(t) == "PointerType") {
            values::Elements::Pointers
        } else if let Some(elem) = self.record_elements(args[0], false, depth + 1)? {
            values::Elements::Records(elem)
        } else { self.slice_rows(args[0], depth + 1)? };
        let region = self.slice_region(a, args.get(2).copied(), frame)?;
        let n = self.integer(args[1], frame, depth + 1)?;
        if !(1..=1_000_000).contains(&n) {
            return Err(self.gap(
                a,
                "Zero-length or large allocations require a separate allocator proof.",
            ));
        }
        self.allocate_slice(a, n, elements, region, failure_panics)
    }
    fn allocate_slice(
        &mut self, a: Ref, n: i32, elements: values::Elements,
        region: Option<arenas::Region>, failure_panics: bool,
    ) -> Result<Value> {
        // An ignored optional allocator error can leave a nil slice. Explore
        // that continuation as well as success. Some allocators trap first,
        // so failure alone cannot establish a concrete unsafe witness.
        // When failure panics, only the success case can reach the next step.
        // A clone of an empty view has no accessible slots on either
        // outcome, including a source made empty by allocation failure.
        let success = n == 0 || failure_panics || self.decisions.next().ok_or(Stop::Branch(a))?;
        let n = if success {
            n
        } else {
            self.feasibility_gap.get_or_insert_with(|| Event::at(self.r, a,
                "This path needs allocation failure to return an empty slice and continue. The allocator can terminate the process instead.").with_context(self.r, self.r.sources[a.file].text(a.node), &self.calls, self.detailed));
            0
        };
        if success && n > 0 {
            if region.is_none() && self.coverage.reclaimed.contains_key(&a) {
                self.heap_cleanup.push((a,HeapOwner::Slice(self.allocations.len())));
            } else { self.observe_allocation(a, region); }
        }
        let id = self.allocations.len();
        self.allocations.push(Allocation {
            site: a,
            local: false,
            region,
            len: n as usize,
            freed: false,
            entries: BTreeMap::new(),
            elements,
        });
        self.record(
            a,
            format!(
                "Allocate {} {} (allocation {}).",
                n,
                match elements {
                    values::Elements::Integers => "integers",
                    values::Elements::Bytes => "bytes",
                    values::Elements::Plain => "scalar elements",
                    values::Elements::Strings => "string headers",
                    values::Elements::Pointers => "pointers",
                    values::Elements::Records(_) => "records",
                    _ => "row headers",
                },
                id + 1
            ),
        );
        Ok(Value::Slice {
            id,
            start: 0,
            len: n as usize,
        })
    }

    fn released_argument(&self, arg: Ref) -> Stop {
        self.gap(arg, "The checked fn requires live input. This argument aliases released storage at call entry. Move cleanup after the call and check the effects of the other arguments.")
    }
    fn call(&mut self, a: Ref, frame: &Frame, depth: usize) -> Result<Value> {
        let target = self.field(a, "callee")?;
        let args = self.list(a, "args");
        let extremum = self.r.native_builtin(target, "max") || self.r.native_builtin(target, "min");
        if self.read_only
            && !(extremum
                || super::direct_name(self.r, target)
                    && self.r.symbol(target).is_some_and(|i| {
                        self.procedures.contains_key(&self.r.symbols[i].reference)
                    }))
        {
            return Err(self.gap(
                a,
                "The argument contains a call with unverified read-only effects.",
            ));
        }
        if self.r.native_builtin(target,"int") && args.len()==1 && matches!(self.kind(args[0]),"Ident"|"Literal") {
            return match self.expr(args[0],frame,depth+1)? {
                v @ Value::Int(_)=>Ok(v),
                _=>Err(self.gap(a,"The input needs an exact integer representation.")),
            };
        }
        if !self.sets.is_empty() && args.len()==1 && self.kind(args[0])=="Ident" &&
            !self.s(a).node(a.node).spans.contains_key("ellipsis") {
            if let Some(&Value::Set(id))=frame.get(self.text(args[0])) {
                if crate::evaluation::library_member(self.r,target,"thor:sets").as_deref()==Some("clone") {
                    return self.copy_table(a,id,None,depth+1);
                }
            }
        }
        if extremum && args.len() == 2 {
            let ordered = args
                .iter()
                .filter(|x| !self.inert_argument(**x, frame))
                .count()
                < 2;
            let previous = self.read_only;
            self.read_only |= !ordered;
            let pair = (|| -> Result<(i32, i32)> {
                let x = self.integer(args[0], frame, depth + 1)?;
                let y = self.integer(args[1], frame, depth + 1)?;
                Ok((x, y))
            })();
            self.read_only = previous;
            let (x,y)=match pair {
                Err(Stop::Violation(_)|Stop::Trap(_)) if !ordered=>return Err(self.gap(a,"One computed argument does not return normally. Its execution order relative to its sibling needs a proof.")),
                other=>other?,
            };
            return Ok(Value::Int(if self.r.native_builtin(target, "max") {
                x.max(y)
            } else {
                x.min(y)
            }));
        }
        self.allocation_region(a, self.arenas.ambient)?;
        if self.is_slice_clone(target) {
            return self.clone_slice(a, &args, frame, depth + 1, false);
        }
        if let Some(returns_count) = super::startup::output(self.r, target) {
            // A full view of a live binding cannot change or trap before
            // its siblings. Inspect the backing at the actual output site.
            if args.len() > 1 && args.iter().any(|v| !matches!(self.kind(*v), "Literal" | "Ident")
                && !(self.direct_view(*v, frame) && self.role(*v, "low").is_none()
                    && self.role(*v, "high").is_none())) {
                return Err(self.gap(a, "Computed output arguments need an evaluation-order proof."));
            }
            for arg in args {
                match self.expr(arg, frame, depth + 1)? {
                    Value::Int(_)
                    | Value::Bool(_)
                    | Value::UnknownInt
                    | Value::UnknownBool
                    | Value::Text
                    | Value::Byte(_)
                    | Value::PlainScalar
                    | Value::Arguments => {}
                    Value::Slice { id, len: 0, .. } if self.released(id) => {
                        return Err(self.gap(arg, "The output view has released backing, but its length is zero. No invalid element read has been established."));
                    }
                    Value::Slice { id, .. }
                        if self.allocations[id].elements.flat() =>
                    {
                        self.live(arg, id)?
                    }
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
                        Event::at(self.r, a, "The number of bytes written depends on the output stream.").with_context(
                            self.r,
                            self.r.sources[a.file].text(a.node),
                            &self.calls,
                            self.detailed,
                        )
                    });
                }
                return Ok(Value::UnknownInt);
            }
            return Ok(Value::Unit);
        }
        let name = self.r.sources[a.file]
            .text(target.node)
            .rsplit('.')
            .next()
            .unwrap_or("");
        if matches!(name, "arena_free_all" | "arena_destroy") {
            if let Some((_, id)) = self.arena_operand(a, name, frame) {
                self.end_arena(a, id, name == "arena_destroy")?;
                return Ok(Value::Unit);
            }
        }
        if self.r.native_builtin(target, "make") {
            if let Some(ty)=args.first().and_then(|t|self.map_type(*t,depth+1)) {
                if args.len() != 1 {
                    return Err(self.gap(a, "This map needs a contract for its allocator or initial capacity."));
                }
                return self.make_map(a, ty, false);
            }
        }
        if self.r.native_builtin(target, "make") && matches!(args.len(), 2 | 3) {
            if self.kind(args[0])=="DynamicArrayType" {
                return self.make_buffer(a,&args,frame,depth);
            }
            return self.make_slice(a, &args, frame, depth, false);
        }

        if self.r.native_builtin(target, "assert") && args.len() == 1 {
            if self.assertions {
                match self.expr(args[0], frame, depth + 1)? {
                    Value::Bool(true) => {}
                    Value::Bool(false) => return Err(Stop::Trap(None)),
                    _ => return Err(self.gap(a, "Could not prove whether the assertion terminates this path.")),
                }
            }
            return Ok(Value::Unit);
        }
        if self.r.native_builtin(target,"delete_key") {
            if !self.s(a).node(a.node).parent.is_some_and(|p|self.s(a).node(p).kind=="ExpressionStatement") {
                return Err(self.gap(a,"Use both returned map-removal values or explicitly discard them."));
            }
            self.map_remove(a,&args,frame,depth+1)?;
            return Ok(Value::Unit);
        }
        if self.r.native_builtin(target,"clear") && args.len()==1 {
            if self.kind(args[0])=="Ident" {
                if let Some(&Value::Set(id))=frame.get(self.text(args[0])) {
                    self.edit_set(a,id,None,frame)?;
                    return Ok(Value::Unit);
                }
            }
            self.map_clear(a,args[0],frame)?;
            return Ok(Value::Unit);
        }
        if self.r.native_builtin(target, "free") && args.len() == 1 {
            if !self.s(a).node(a.node).parent.is_some_and(|p| self.s(a).node(p).kind == "ExpressionStatement") {
                return Err(self.gap(a, "Consuming the allocator result needs a verified error contract."));
            }
            let value = self.expr(args[0], frame, depth + 1)?;
            if matches!(value,Value::IntAddress(_)) && self.arenas.ambient.is_none() {
                return Err(Stop::Violation(Event::at(self.r,a,"Free attempts to release a stack integer.")));
            }
            self.free_record(a, value)?;
            return Ok(Value::Unit);
        }
        if self.r.native_builtin(target, "new") && args.len() == 1 {
            let ty = self.unalias(args[0], depth + 1)?;
            if values::number(self.r, ty) || self.kind(ty) == "StructType" {
                return self.optional_record(a, ty, depth + 1);
            }
        }
        if self.r.native_builtin(target, "delete") && args.len() == 1 {
            if let Some(id)=self.map_binding(args[0],frame) {
                self.release_map(a,id)?;
                return Ok(Value::Unit);
            }
            let val = self.expr(args[0], frame, depth + 1)?;
            self.release(a, val)?;
            return Ok(Value::Unit);
        }
        if self.r.native_builtin(target, "copy") {
            if let [dst,src]=args.as_slice() {
                return self.copy_slice(a,*dst,*src,frame,depth+1);
            }
        }
        if self.r.native_builtin(target, "len") && args.len() == 1 {
            if let Some(id)=self.table_source(args[0],frame,depth+1)? {return Ok(Value::Int(id.len as i32));}
            if let Some(id)=self.map_binding(args[0],frame) {return Ok(Value::Int(self.maps.len(id)));}
            return match self.sequence_value(args[0], frame, depth + 1)? {
                Value::CallbackWindow(view) => Ok(Value::Int(view.len as i32)),
                Value::Slice { len, .. } => Ok(Value::Int(len as i32)),
                Value::EmptyRow => Ok(Value::Int(0)),
                Value::Text => {
                    self.feasibility_gap.get_or_insert_with(|| Event::at(self.r,a,
                        "The length of this string is unknown. An outcome depending on it needs a reachability proof."));
                    Ok(Value::UnknownInt)
                }
                Value::GrowingRow(_) => {
                    self.feasibility_gap.get_or_insert_with(|| {
                        Event::at(
                            self.r,
                            a,
                            "This row length depends on earlier allocation outcomes.",
                        )
                        .with_context(
                            self.r,
                            self.r.sources[a.file].text(a.node),
                            &self.calls,
                            self.detailed,
                        )
                    });
                    Ok(Value::UnknownInt)
                }
                _ => Err(self.gap(a, "The built-in len requires a supported slice header.")),
            };
        }
        if self.r.native_builtin(target, "append") {
            return self.append_row(a, &args, frame, depth + 1);
        }
        let callback = match self.r.sources[target.file].node(target.node).kind.as_str() {
            "Ident" => frame.get(self.text(target)).and_then(|v|match v {
                Value::Callback(t)=>Some(*t), Value::Pointer(None)=>Some(Target::Nil), _=>None
            }),
            "Selector" if self.graph_operand(target,frame,depth+1)? => {
                for &arg in &args {
                    if !self.inert_argument(arg,frame) && !self.graph_operand(arg,frame,depth+1)? {
                        return Err(self.gap(arg,"The callback field and its arguments need a verified evaluation order."));
                    }
                }
                let (id,name)=self.record_place(target,frame,depth+1)?;
                match self.read_record(id,&name) {
                    Value::Callback(t)=>Some(t),
                    _=>return Err(self.gap(target,"The selected record field has no verified callback target.")),
                }
            }
            "Index" => if let Some(id)=self.table_source(self.field(target,"expr")?,frame,depth+1)? {
                if args.iter().any(|v|!self.inert_argument(*v,frame)) {
                    return Err(self.gap(a,"The indexed callback and its arguments need a verified evaluation order."));
                }
                let Value::Callback(t)=self.read_table(target,id,frame,depth+1)? else {unreachable!()};
                self.coverage.checked(target);
                Some(t)
            } else {None},
            _=>None,
        };
        if let Some(Target::Unknown(source))=callback {
            return Err(self.gap(a,format!("The selected callback '{}' has no verified runtime target.",self.text(source))));
        }
        if matches!(callback,Some(Target::Nil)) {
            if args.iter().any(|arg|!self.inert_argument(*arg,frame)) {
                return Err(self.gap(a,"A nil callback was selected, but evaluating its arguments may prevent the call."));
            }
            for arg in args {self.expr(arg,frame,depth+1)?;}
            return Err(Stop::Violation(Event::at(self.r,a,"The selected callback is nil at this call.")));
        }
        let proc = if let Some(Target::Body(body))=callback {Some(body)} else {self.named_callback(target,depth+1)?};
        let Some(proc) = proc else {
            let reason = match self.r.symbol(target).map(|id| &self.r.symbols[id]) {
                Some(sym)
                    if matches!(sym.name.as_str(), "SetTraceLogLevel" | "InitWindow")
                        && self.r.sources[target.file]
                            .collection_roots
                            .get("vendor")
                            .is_some_and(|root| {
                                self.r.sources[sym.reference.file].path.parent() == Some(root.join("raylib").as_path())
                            }) =>
                {
                    format!("The concrete execution stops at Raylib {}. The structural proof checks its window state and arguments.", sym.name)
                }
                _ => missing_call_effects(self.r, target),
            };
            let mut event = Event::at(self.r, a, reason).with_context(self.r, self.text(a), &self.calls, self.detailed);
            if let Some(context) = &mut event.context {
                context.argument_state = self.argument_state(&args, frame);
            }
            return Err(Stop::Gap(event));
        };
        // Named arguments are evaluated in source order. Only bind the
        // resulting values to formals once all operands have been checked.
        let mut args = args;
        let order = if args.iter().any(|arg| self.kind(*arg) == "FieldValue") {
            if !matches!(args.len(), 1 | 2) || self.s(proc).node(proc.node).data["pure"] != true {
                return Err(self.gap(a, "This named call needs a verified argument and result contract."));
            }
            let sig = self.field(proc, "type")?;
            let ordered = self.r.arrange_arguments(sig, &args)
                .filter(|groups| groups.len() == args.len() && groups.iter().all(|g| g.len() == 1))
                .ok_or_else(|| self.gap(a, "Named arguments need an exact formal binding."))?;
            for arg in &mut args {
                if self.kind(*arg) == "FieldValue" {
                    *arg = self.field(*arg, "value")?;
                }
            }
            Some(ordered)
        } else { None };
        if args
            .iter()
            .filter(|arg| !self.inert_argument(**arg, frame))
            .count()
            > 1
        {
            return Err(self.gap(
                a,
                "Multiple nontrivial arguments need an evaluation-order proof before their memory effects can be combined.",
            ));
        }
        let mut values = Vec::with_capacity(args.len());
        for &arg in &args {
            let val = if let ("Ident", Some(&Value::LocalRecord(id))) = (self.kind(arg), frame.get(self.text(arg))) {
                if args.len() != 1 || self.s(proc).node(proc.node).data["pure"] == true {
                    return Err(self.gap(arg, "A record copy here needs a separate argument and ownership proof."));
                }
                self.copy_record(arg, id, depth + 1)?
            } else if self.kind(arg) == "Unary"
                && self.s(arg).node(arg.node).op == "&"
                && self.role(arg, "expr").is_some_and(|e| {
                    self.kind(e) == "Ident"
                        && matches!(frame.get(self.text(e)), Some(Value::Slice { .. }))
                }) {
                let e = self.field(arg, "expr")?;
                let Value::Slice { id, start, len } = frame[self.text(e)] else {
                    return Err(self.gap(arg, "Unverified header borrow."));
                };
                Value::HeaderBorrow { id, start, len }
            } else {
                self.expr(arg, frame, depth + 1)?
            };
            values.push(val);
        }
        if self.s(proc).node(proc.node).data["pure"] == true && !self.read_only
            && self.sequenced_calls && matches!(values.len(), 1 | 2)
            && values.iter().any(|v| matches!(v, Value::Slice { .. } | Value::EmptyRow))
        {
            if let Some(order) = &order {
                if !order.iter().all(|group| args.contains(&group[0])) {
                    return Err(self.gap(a, "The reader needs all arguments explicitly supplied."));
                }
                if order[0][0] != args[0] && values.len() == 2 {
                    values.swap(0, 1);
                    args.swap(0, 1);
                }
            }
            if let Some((access, param, view)) = self.reader_projection(proc, a, &values) {
                // The projection requires exactly one slice. Keep its source
                // argument for entry diagnostics even for reordered calls.
                let input = values.iter().position(|v| matches!(v, Value::Slice { .. } | Value::EmptyRow))
                    .ok_or_else(|| self.gap(a, "Unknown reader input."))?;
                return self.read_projection(a, args[input], access, param, view, depth + 1);
            }
        }
        if order.is_some() {
            return Err(self.gap(a, "This named call needs a verified argument and result contract."));
        }
        // A later argument may invalidate an earlier one. The checked fn's
        // preconditions must hold when it starts, after ALL argument effects.
        if self.s(proc).node(proc.node).data["pure"] == true {
            for (&arg, &value) in args.iter().zip(&values) {
                match value {
                    Value::HeaderBorrow { .. } | Value::GrowingRow(_) =>
                        return Err(self.gap(arg, "This checked fn requires a proof for a borrowed slice header.")),
                    Value::Slice { id, .. } if self.released(id) =>
                        return Err(self.released_argument(arg)),
                    Value::Slice { id, .. } if !self.allocations[id].elements.flat() =>
                        return Err(self.gap(arg, "The checked fn needs a proof for each nested input at call entry.")),
                    _ => {}
                }
            }
        }
        if callback.is_some() {
            let src=self.s(proc);
            let name=src.node(proc.node).parent.and_then(|decl|src.group(decl,"names").first()).map(|n|src.text(*n)).unwrap_or("<anonymous>");
            self.record(a,format!("Call callback '{}' through '{}'.",name,self.text(target)));
        } else {
            self.record(a, format!("Call '{}'.", self.text(target)));
        }
        let previous=self.sequenced_calls;
        self.sequenced_calls &= self.s(a).node(a.node).parent.is_some_and(|p|{
            let s=self.s(a);
            match s.node(p).kind.as_str() {
                "ExpressionStatement"=>true,
                "Return"|"Declaration"=>s.group(p,"values")==[a.node],
                "Assignment"=>s.node(p).op=="=" && s.group(p,"rhs")==[a.node]
                    && matches!(s.group(p,"lhs"),[lhs] if s.node(*lhs).kind=="Ident"),
                _=>false,
            }
        });
        let result=self.procedure(proc, a, &values, depth + 1);
        self.sequenced_calls=previous;
        for value in values {
            if let Value::LocalRecord(id) = value { self.expire_local(id); }
        }
        result
    }
}
