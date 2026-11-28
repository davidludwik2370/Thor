//! Experimental, bounded fn liveness dataflow. This is not a safety certificate.
//! Summaries are local to this resolved command, never trusted across revisions.
use crate::{
    ast::NodeId,
    diagnostic::{Error, Result},
    semantics::{Constant, Ref, Resolver, Substitutions, Type},
};
use serde_json::{json, Value as Json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[path = "fnsafety_contracts.rs"]
mod contracts;
#[path = "fnsafety_expr.rs"]
mod expr;
#[path = "fnsafety_flow.rs"]
mod flow;
#[path = "fnsafety_heap.rs"]
mod heap;
#[path = "fnsafety_switch.rs"]
mod switches;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum Mode {
    #[default]
    Off,
    Prototype,
    Strict,
}
impl Mode {
    pub fn parse(text: &str) -> Result<Self> {
        match text {
            "off" => Ok(Self::Off),
            "prototype" => Ok(Self::Prototype),
            "strict" => Ok(Self::Strict),
            _ => Err(Error::usage(
                "--fn-safety: choose off, prototype, or strict",
            )),
        }
    }
    pub fn enabled(self) -> bool {
        self != Self::Off
    }
}

const LIVE: u8 = 1;
const DEAD: u8 = 2;
const ABSENT: u8 = 4;
const NON_NIL: u8 = 1;
const NIL: u8 = 2;
const MAX_DEPTH: usize = 64;
const MAX_FACTS: usize = 512;
const MAX_STEPS: usize = 32_768;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Origin {
    Input(usize, Vec<String>),
    Owned(Ref, usize),
    Opaque(Ref, usize, Vec<String>),
    Stack(Ref),
    Static,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Location {
    owner: Origin,
    path: Vec<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Value {
    refs: BTreeSet<Origin>,
    fields: BTreeMap<String, Value>,
    targets: BTreeSet<Ref>,
    callable: u8,
    pointer: u8,
    pointer_guarded: bool,
    callable_guarded: bool,
    callbacks: BTreeSet<Origin>,
    unknown: bool,
    view: bool,
    locations: BTreeSet<Location>,
    opaque: Option<(Ref, usize, Vec<String>)>,
    length: Option<usize>,
    capacity: Option<usize>,
    big_empty: bool,
}
impl Value {
    fn join(&mut self, other: &Self) {
        if self.opaque != other.opaque {
            if self.opaque.is_some() && other.opaque.is_some() {
                self.unknown = true;
            }
            if self.opaque.is_none() {
                self.opaque = other.opaque.clone();
            }
        }
        if self.length != other.length {
            self.length = None;
        }
        if self.capacity != other.capacity {
            self.capacity = None;
        }
        self.refs.extend(other.refs.iter().cloned());
        self.targets.extend(&other.targets);
        self.callable |= other.callable;
        self.pointer |= other.pointer;
        self.big_empty &= other.big_empty;
        self.pointer_guarded &= other.pointer_guarded;
        self.callable_guarded &= other.callable_guarded;
        self.callbacks.extend(other.callbacks.iter().cloned());
        self.unknown |= other.unknown;
        self.view |= other.view;
        self.locations.extend(other.locations.iter().cloned());
        for (name, value) in &other.fields {
            self.fields.entry(name.clone()).or_default().join(value);
        }
    }
    fn opaque_origins(&self, into: &mut BTreeSet<Origin>) {
        into.extend(
            self.refs
                .iter()
                .filter(|origin| matches!(origin, Origin::Opaque(..)))
                .cloned(),
        );
        if let Some((site, slot, path)) = &self.opaque {
            into.insert(Origin::Opaque(*site, *slot, path.clone()));
        }
        for value in self.fields.values() {
            value.opaque_origins(into);
        }
    }
    fn origins(&self, into: &mut BTreeSet<Origin>) {
        into.extend(self.refs.iter().cloned());
        for value in self.fields.values() {
            value.origins(into);
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct State {
    env: BTreeMap<Ref, Value>,
    life: BTreeMap<Origin, u8>,
    deferred: Vec<(Ref, Value)>,
    stopped: bool,
    heap: BTreeMap<Location, Value>,
    written: BTreeSet<Location>,
    opaque_calls: BTreeSet<Ref>,
    opaque_types: BTreeMap<Origin, Type>,
}
impl State {
    fn join(&mut self, other: &Self) {
        self.stopped &= other.stopped;
        for (key, value) in &other.env {
            self.env.entry(*key).or_default().join(value);
        }
        let keys = self
            .life
            .keys()
            .chain(other.life.keys())
            .cloned()
            .collect::<BTreeSet<_>>();
        for key in keys {
            let value = self.life.get(&key).copied().unwrap_or(ABSENT)
                | other.life.get(&key).copied().unwrap_or(ABSENT);
            self.life.insert(key, value);
        }
        // Conditional defers cannot be represented as unconditional cleanup.
        for entry in &other.deferred {
            if !self.deferred.contains(entry) {
                self.deferred.push(entry.clone());
            }
        }
        let keys = self
            .heap
            .keys()
            .chain(other.heap.keys())
            .cloned()
            .collect::<BTreeSet<_>>();
        for key in keys {
            let a = heap::stored(self, &key);
            let b = heap::stored(other, &key);
            let mut value = a.unwrap_or_default();
            value.join(&b.unwrap_or_default());
            self.heap.insert(key, value);
        }
        self.written.extend(other.written.iter().cloned());
        self.opaque_calls.extend(other.opaque_calls.iter().copied());
        for (origin, typ) in &other.opaque_types {
            self.opaque_types
                .entry(origin.clone())
                .and_modify(|old| {
                    if old != typ {
                        *old = Type::Unknown;
                    }
                })
                .or_insert_with(|| typ.clone());
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Control {
    Next,
    Return,
    Break,
    Continue,
    Fallthrough,
    Stop,
}
#[derive(Clone)]
struct Exit {
    state: State,
    control: Control,
    values: Vec<Value>,
    at: Ref,
}
#[derive(Clone, Default, PartialEq, Eq)]
struct Summary {
    results: Vec<Value>,
    graph: BTreeMap<Location, Value>,
    opaque_types: BTreeMap<Origin, Type>,
    input_life: BTreeMap<Origin, u8>,
    complete: bool,
    reads: BTreeSet<Origin>,
    writes: BTreeMap<Location, Value>,
    definite_writes: BTreeSet<Location>,
    conflicts: BTreeSet<(Origin, Origin)>,
    escaped_life: BTreeMap<Origin, u8>,
    callback_preconditions: BTreeSet<Origin>,
    pointer_preconditions: BTreeSet<Origin>,
    pointer_conditions: BTreeSet<Origin>,
    callback_conditions: BTreeSet<Origin>,
    terminates: bool,
}
#[derive(Clone)]
struct Frame {
    procedure: Ref,
    bindings: Substitutions,
    steps: usize,
    uncertain: usize,
    reads: BTreeSet<Origin>,
    conflicts: BTreeSet<(Origin, Origin)>,
    callback_preconditions: BTreeSet<Origin>,
    pointer_preconditions: BTreeSet<Origin>,
    pointer_conditions: BTreeSet<Origin>,
    callback_conditions: BTreeSet<Origin>,
}

type EntryFacts = BTreeMap<Origin, (u8, u8)>;
type SummaryKey = (Ref, Substitutions, EntryFacts);

struct Check<'a, 'r> {
    r: &'r mut Resolver<'a>,
    summaries: HashMap<SummaryKey, Summary>,
    active: HashSet<SummaryKey>,
    issues: BTreeMap<(Ref, bool, String), Json>,
    gaps: BTreeSet<(Ref, String)>,
    roots: BTreeSet<Ref>,
    type_shapes: HashMap<Type, bool>,
    generation: usize,
    estimates: HashMap<SummaryKey, Summary>,
    recursive: BTreeSet<Ref>,
    entries: Vec<EntryFacts>,
}

pub(crate) fn analyze(r: &mut Resolver<'_>, mode: Mode) -> Result<Vec<Json>> {
    let _phase = crate::profile::span("analysis.fn_safety");
    let roots = r
        .sources
        .iter()
        .enumerate()
        .filter(|(_, s)| s.thor && !s.excluded && !s.shared_native)
        .flat_map(|(file, s)| {
            s.nodes
                .iter()
                .enumerate()
                .filter(|(_, n)| n.kind == "Procedure" && n.data["pure"] == true)
                .map(move |(i, _)| Ref {
                    file,
                    node: NodeId(i),
                })
        })
        .collect::<BTreeSet<_>>();
    crate::profile::count("fn_safety.roots", roots.len() as u64);
    if roots.is_empty() {
        return Ok(vec![]);
    }
    // Callback signatures can introduce a polymorphic result name without a
    // lexical parameter symbol in the outer body. Include those slots too;
    // otherwise the unspecialized template would be checked as another root.
    let slots = roots
        .iter()
        .map(|root| {
            let source = &r.sources[root.file];
            let mut names = crate::specialization::parameters(*root, r)
                .into_iter()
                .map(|(name, _, _)| name)
                .collect::<BTreeSet<_>>();
            if let Some(signature) = source.role(root.node, "type") {
                for node in source.descendants(signature) {
                    if source.node(node).kind == "PolyType"
                        && !source.ancestors(node).any(|parent| {
                            source.node(parent).kind == "Procedure" && parent != root.node
                        })
                    {
                        names.insert(source.names.get(source.node(node).name).to_string());
                    }
                }
            }
            (*root, names)
        })
        .collect::<BTreeMap<_, _>>();
    let generic = slots
        .iter()
        .filter(|(_, slots)| !slots.is_empty())
        .map(|(root, _)| *root)
        .collect::<BTreeSet<_>>();
    let mut entries = roots
        .iter()
        .filter(|root| !generic.contains(root))
        .map(|root| (*root, Substitutions::new()))
        .collect::<Vec<_>>();
    entries.extend(
        r.callback_instances
            .iter()
            .cloned()
            .filter(|(root, bindings)| roots.contains(root) && bindings.values().all(concrete)),
    );
    // Generic bodies are checked in their concrete call contexts, including
    // calls from ordinary proc code and calls beneath #run.
    let calls = r
        .sources
        .iter()
        .enumerate()
        .filter(|(_, s)| s.thor && !s.excluded && !s.shared_native)
        .flat_map(|(file, s)| {
            s.nodes
                .iter()
                .enumerate()
                .filter(|(_, n)| n.kind == "Call")
                .map(move |(i, _)| Ref {
                    file,
                    node: NodeId(i),
                })
        })
        .collect::<Vec<_>>();
    for call in calls {
        let Some(callee) = r.sources[call.file]
            .role(call.node, "callee")
            .map(|node| Ref { node, ..call })
        else {
            continue;
        };
        if !r
            .candidates(callee)
            .iter()
            .any(|target| generic.contains(target))
        {
            continue;
        }
        for plan in r.call_plans(call, &Substitutions::new()) {
            if roots.contains(&plan.procedure) && plan.bindings.values().all(concrete) {
                entries.push((plan.procedure, plan.bindings));
            }
        }
    }
    entries.retain(|(root, bindings)| {
        slots[root]
            .iter()
            .all(|name| bindings.get(name).is_some_and(concrete))
    });
    entries.sort_by_cached_key(|(at, bindings)| {
        (*at, serde_json::to_string(bindings).unwrap_or_default())
    });
    entries.dedup();
    let mut check = Check {
        r,
        summaries: HashMap::new(),
        active: HashSet::new(),
        issues: BTreeMap::new(),
        gaps: BTreeSet::new(),
        roots,
        type_shapes: HashMap::new(),
        generation: 0,
        estimates: HashMap::new(),
        recursive: BTreeSet::new(),
        entries: vec![],
    };
    for (root, bindings) in &entries {
        check.procedure(*root, bindings.clone(), EntryFacts::new(), 0);
    }
    if !check.recursive.is_empty() {
        let mut stable = false;
        for _ in 0..16 {
            crate::profile::count("fn_safety.recursive_rounds", 1);
            check.estimates = std::mem::take(&mut check.summaries);
            check.issues.clear();
            check.gaps.clear();
            check.generation = 0;
            for (root, bindings) in &entries {
                check.procedure(*root, bindings.clone(), EntryFacts::new(), 0);
            }
            if check.summaries == check.estimates {
                stable = true;
                break;
            }
        }
        if !stable {
            for root in check.recursive.clone() {
                check.gap(
                    root,
                    "recursive ownership summaries did not converge in sixteen passes",
                );
            }
        }
    }
    for root in check.roots.clone() {
        if !check
            .summaries
            .keys()
            .any(|(procedure, _, _)| *procedure == root)
            && check.branch_status(root, &Substitutions::new()) != Some(false)
        {
            check.gap(
                root,
                "generic fn has no concrete specialization in this build",
            );
        }
    }
    crate::profile::count("fn_safety.functions", check.summaries.len() as u64);
    crate::profile::count(
        "fn_safety.complete_summaries",
        check
            .summaries
            .values()
            .filter(|summary| summary.complete)
            .count() as u64,
    );
    crate::profile::count("fn_safety.unverified", check.gaps.len() as u64);
    let mut diagnostics = check.issues.into_values().collect::<Vec<_>>();
    for (at, message) in check.gaps {
        let source = &check.r.sources[at.file];
        let mut error = Error::at(source, source.node(at.node).span,
            format!("fn safety prototype cannot verify: {message}. This is an incomplete check, not a memory-safety certificate."));
        error.diagnostics[0]["type"] = json!(if mode == Mode::Strict {
            "error"
        } else {
            "info"
        });
        error.diagnostics[0]["code"] = json!("thor/fn-safety-unverified");
        diagnostics.extend(error.diagnostics);
    }
    if diagnostics.iter().any(|d| d["type"] == "error") {
        let mut error = Error::new("fn safety prototype rejected this program");
        error.diagnostics = diagnostics;
        return Err(error);
    }
    Ok(diagnostics)
}

impl Check<'_, '_> {
    fn role(&self, at: Ref, role: &str) -> Option<Ref> {
        self.r.sources[at.file]
            .role(at.node, role)
            .map(|node| Ref { node, ..at })
    }
    fn group(&self, at: Ref, role: &str) -> Vec<Ref> {
        self.r.sources[at.file]
            .group(at.node, role)
            .iter()
            .map(|node| Ref { node: *node, ..at })
            .collect()
    }
    fn kind(&self, at: Ref) -> &str {
        self.r.sources[at.file].node(at.node).kind.as_str()
    }
    fn text(&self, at: Ref) -> &str {
        self.r.sources[at.file].text(at.node)
    }
    fn symbol(&self, at: Ref) -> Ref {
        self.r
            .symbol(at)
            .map(|i| Ref {
                file: self.r.symbols[i].reference.file,
                node: self.r.symbols[i].name_node,
            })
            .unwrap_or(at)
    }
    fn binding_path(&self, mut at: Ref) -> Option<(Ref, Vec<String>)> {
        let mut path = vec![];
        for _ in 0..MAX_DEPTH {
            if self.kind(at) == "Selector" {
                path.push(self.text(self.role(at, "field")?).to_string());
                at = self.role(at, "expr")?;
            } else if let Some(projection) = self
                .r
                .symbol(at)
                .and_then(|i| self.r.symbols[i].projection.as_ref())
            {
                path.push(projection.member.clone());
                at = projection.owner;
            } else {
                path.reverse();
                return Some((self.symbol(at), path));
            }
        }
        None
    }
    fn typ(&mut self, at: Ref, frame: &Frame) -> Type {
        self.context_type(at, frame, 0)
    }
    fn context_type(&mut self, at: Ref, frame: &Frame, depth: usize) -> Type {
        let typ = self.r.specialized_type(at, &frame.bindings);
        if typ.is_unknown() && depth <= 24 {
            // Native inference can curtail a recursive call's result query.
            // Its explicit, specialized signature still supplies the contract.
            if self.kind(at) == "Call" {
                let plans = self.r.call_plans(at, &frame.bindings);
                let mut results = vec![];
                for plan in plans {
                    if let Some(signature) = self.role(plan.procedure, "type") {
                        if let Some((_, Some(result))) = self.r.fields(signature, "results").first()
                        {
                            results.push(self.r.specialized_type(*result, &plan.bindings));
                        }
                    }
                }
                if let Some(first) = results.first() {
                    if first.resolved() && results.iter().all(|t| t == first) {
                        return first.clone();
                    }
                }
            }
            if self.kind(at) == "Binary" {
                if let (Some(left), Some(right)) = (self.role(at, "left"), self.role(at, "right")) {
                    let left = self.context_type(left, frame, depth + 1);
                    let right = self.context_type(right, frame, depth + 1);
                    if left == right && left.numeric() {
                        return left;
                    }
                }
            }
        }
        if !typ.is_unknown() || depth > 24 || self.kind(at) != "Compound" {
            return typ;
        }
        let source = &self.r.sources[at.file];
        let Some(parent) = source.node(at.node).parent else {
            return typ;
        };
        let mut child = at;
        let mut parent = Ref { node: parent, ..at };
        if self.kind(parent) == "FieldValue" {
            child = parent;
            let Some(owner) = self.r.sources[at.file].node(parent.node).parent else {
                return typ;
            };
            parent = Ref { node: owner, ..at };
        }
        if self.kind(parent) == "Compound" {
            let container = self.context_type(parent, frame, depth + 1);
            if let Some(elem) = container.element() {
                return elem.clone();
            }
            let fields = self.r.record_fields(&container);
            if let Some(name) = self.role(child, "field") {
                return fields
                    .into_iter()
                    .find(|(name_, _)| name_ == self.text(name))
                    .map(|(_, typ)| typ)
                    .unwrap_or(typ);
            }
            if let Some(i) = self.group(parent, "elems").iter().position(|e| *e == child) {
                return fields.get(i).map(|(_, t)| t.clone()).unwrap_or(typ);
            }
        }
        if self.kind(parent) == "Return" {
            let i = self
                .group(parent, "values")
                .iter()
                .position(|v| *v == child)
                .unwrap_or(0);
            if let Some(signature) = self.role(frame.procedure, "type") {
                if let Some((_, Some(result))) = self.r.fields(signature, "results").get(i) {
                    return self.r.specialized_type(*result, &frame.bindings);
                }
            }
        }
        typ
    }
    fn gap(&mut self, at: Ref, message: &str) {
        self.generation += 1;
        self.gaps.insert((at, message.into()));
    }
    fn issue(&mut self, at: Ref, origin: Option<&Origin>, frame: &Frame, message: &str) {
        if frame.uncertain != 0 {
            self.gap(at, message);
            return;
        }
        self.generation += 1;
        let source = &self.r.sources[at.file];
        let mut error = Error::at(
            source,
            source.node(at.node).span,
            format!("fn safety: {message}"),
        );
        error.diagnostics[0]["code"] = json!("thor/fn-safety");
        if let Some(
            Origin::Owned(origin, _) | Origin::Opaque(origin, _, _) | Origin::Stack(origin),
        ) = origin
        {
            error.diagnostics[0]["related"] = json!([crate::purediagnostics::note(
                self.r.sources,
                *origin,
                "This storage originated here."
            )]);
        }
        self.issues
            .insert((at, false, message.into()), error.diagnostics.remove(0));
    }
    fn step(&mut self, at: Ref, frame: &mut Frame, state: &State, depth: usize) -> bool {
        frame.steps += 1;
        if frame.steps > MAX_STEPS
            || state.life.len() + state.heap.len() + state.opaque_types.len() > MAX_FACTS
            || depth > MAX_DEPTH
        {
            self.gap(
                frame.procedure,
                "the bounded flow-analysis budget was reached",
            );
            false
        } else {
            crate::profile::count("fn_safety.nodes", 1);
            let _ = at;
            true
        }
    }
    fn reference_type(&mut self, typ: &Type, depth: usize) -> bool {
        if let Some(value) = self.type_shapes.get(typ) {
            return *value;
        }
        if depth > 24 {
            return true;
        }
        let result = match typ.storage_shape() {
            Type::Scalar { .. }
            | Type::Enum(_)
            | Type::Constant(_)
            | Type::Function(..)
            | Type::Procedure(_) => false,
            Type::Array { elem, .. }
            | Type::Fixed { elem, .. }
            | Type::Vector { elem, .. }
            | Type::Matrix { elem, .. } => self.reference_type(elem, depth + 1),
            Type::Struct(_) | Type::Record(..) | Type::Anonymous(_) => self
                .r
                .record_fields(typ)
                .into_iter()
                .any(|(name, typ)| name != "_" && self.reference_type(&typ, depth + 1)),
            _ => true,
        };
        self.type_shapes.insert(typ.clone(), result);
        result
    }
    fn valid(&mut self, state: &State, value: &Value, at: Ref, frame: &mut Frame) {
        if state.stopped {
            return;
        }
        if value.unknown {
            self.gap(
                at,
                "reference provenance was lost by an unsupported operation",
            );
            return;
        }
        let mut origins = BTreeSet::new();
        value.origins(&mut origins);
        for origin in origins {
            if matches!(&origin, Origin::Input(..)) {
                frame.reads.insert(origin.clone());
                for (released, life) in &state.life {
                    if released != &origin
                        && life & DEAD != 0
                        && matches!(released, Origin::Input(..))
                    {
                        frame.conflicts.insert((released.clone(), origin.clone()));
                    }
                }
            }
            let dead = state.life.get(&origin).is_some_and(|life| life & DEAD != 0)
                || matches!(origin, Origin::Opaque(..))
                    && state.life.iter().any(|(other, life)| {
                        *life & DEAD != 0 && contracts::same_storage(&origin, other)
                    });
            if dead {
                if value.refs.len() > 1
                    && state.life.get(&origin).is_some_and(|life| life & LIVE != 0)
                {
                    self.gap(
                        at,
                        "branch-dependent owner selection requires correlated liveness facts",
                    );
                } else {
                    self.issue(
                        at,
                        Some(&origin),
                        frame,
                        "storage was released on a reachable path before this use",
                    );
                }
            }
        }
    }
    fn valid_head(&mut self, state: &State, value: &Value, at: Ref, frame: &mut Frame) {
        self.valid(
            state,
            &Value {
                refs: value.refs.clone(),
                unknown: value.unknown,
                ..Value::default()
            },
            at,
            frame,
        );
    }
    fn release(&mut self, state: &mut State, value: &Value, at: Ref, frame: &mut Frame) {
        // delete/free are shallow. Dangling child payloads do not make freeing
        // an otherwise live outer allocation an access to those payloads.
        self.valid_head(state, value, at, frame);
        if value.refs.is_empty() && !value.fields.is_empty() {
            let mut origins = BTreeSet::new();
            value.origins(&mut origins);
            if !origins.is_empty() {
                self.gap(
                    at,
                    "cleanup through a nested result needs an exact owner path",
                );
            }
        }
        if value.view {
            self.issue(
                at,
                value.refs.first(),
                frame,
                "a borrowed or interior view cannot be released as its original owner",
            );
        }
        for origin in &value.refs {
            if matches!(origin,Origin::Opaque(_,_,path) if path.iter().any(|p|p=="[]")) {
                self.gap(
                    at,
                    "cleanup of an opaque result element needs a stable index",
                );
            }
            if matches!(origin, Origin::Stack(_) | Origin::Static) {
                self.issue(
                    at,
                    Some(origin),
                    frame,
                    "cleanup requires an allocated owner",
                );
            }
            state.life.insert(origin.clone(), DEAD);
        }
    }
    fn fresh(&mut self, state: &mut State, at: Ref, slot: usize) -> Value {
        let origin = Origin::Owned(at, slot);
        if state.life.contains_key(&origin) {
            self.gap(
                at,
                "repeated allocation at one loop/call site needs generation tracking",
            );
        }
        state.life.insert(origin.clone(), LIVE);
        Value {
            refs: BTreeSet::from([origin]),
            ..Value::default()
        }
    }
}

fn concrete(typ: &Type) -> bool {
    if typ.is_unknown() {
        return false;
    }
    if let Some(elem) = typ.element() {
        return concrete(elem);
    }
    match typ {
        Type::Nominal(_, inner) | Type::SoaStorage(inner) => concrete(inner),
        Type::Record(_, bindings) | Type::Function(_, bindings) | Type::Union(_, bindings) => {
            bindings.iter().all(|(_, typ)| concrete(typ))
        }
        _ => true,
    }
}

fn variant_key(typ: &Type) -> String {
    format!(
        "<variant:{}>",
        serde_json::to_string(typ).unwrap_or_default()
    )
}
