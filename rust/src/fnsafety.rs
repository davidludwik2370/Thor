//! Bounded, fail-closed fn liveness proofs under the valid-input contract.
//! Summaries are local to this resolved command, never trusted across revisions.
use crate::{
    ast::NodeId,
    diagnostic::{Error, Result},
    semantics::{Constant, Ref, Resolver, Substitutions, Type},
};
use serde_json::{json, Value as Json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[path = "fnsafety_constructions.rs"]
mod constructions;
#[path = "fnsafety_contracts.rs"]
mod contracts;
#[path = "fnsafety_expr.rs"]
mod expr;
#[path = "fnsafety_flow.rs"]
mod flow;
#[path = "fnsafety_heap.rs"]
mod heap;
#[path = "fnsafety_pmap.rs"]
mod pmap;
#[path = "fnsafety_scalar.rs"]
mod scalar;
pub(crate) use scalar::scalar_template;
#[path = "fnsafety_switch.rs"]
mod switches;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Off,
    Prototype,
    Strict,
}
impl Default for Mode {
    fn default() -> Self {
        Self::Strict
    }
}
impl Mode {
    pub fn enforced(self, flags: &[String]) -> Self {
        if !flags.iter().any(|f| f == "-no-bounds-check") {
            Self::Strict
        } else {
            self
        }
    }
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
    pub fn name(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Prototype => "prototype",
            Self::Strict => "strict",
        }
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

// Only headers whose selected allocation needs a branch proof carry this map.
type ReadVersions = BTreeMap<Origin, u32>;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Value {
    read_versions: Option<std::rc::Rc<ReadVersions>>,
    refs: BTreeSet<Origin>,
    // An alternative selected another value while this owner was still live.
    conditional: BTreeSet<Origin>,
    // The complete inline array contains these owners, even if no individual
    // element is guaranteed to contain one. Element loads use fields only.
    array_owners: Vec<Origin>,
    fields: BTreeMap<String, Value>,
    targets: BTreeSet<Ref>,
    callable: u8,
    opaque_callable: bool,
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
    // Only meaningful for a joined header with known capacity but
    // no exact length. Never use this bound as an element index.
    spare: usize,
    big_empty: bool,
}
impl Value {
    fn exact_backing(&self) -> Option<&Origin> {
        if self.unknown || self.view || self.refs.len() != 1 || !self.conditional.is_empty() {
            return None;
        }
        self.refs.first().filter(|origin| !matches!(origin,
            Origin::Input(_, path) | Origin::Opaque(_, _, path) if path.iter().any(|step| step == "[]" || step == "@?")))
    }

    fn guaranteed_spare(&self) -> usize {
        match (self.capacity, self.length) {
            (Some(cap), Some(len)) => cap.saturating_sub(len),
            (Some(_), None) => self.spare,
            _ => 0,
        }
    }

    fn join(&mut self, other: &Self) {
        if self.read_versions != other.read_versions {
            self.read_versions = None;
        }
        self.array_owners.retain(|owner| other.array_owners.contains(owner));
        if self.opaque != other.opaque {
            if self.opaque.is_some() && other.opaque.is_some() {
                self.unknown = true;
            }
            if self.opaque.is_none() {
                self.opaque = other.opaque.clone();
            }
        }
        if self.length != other.length || self.length.is_none() {
            self.spare = self.guaranteed_spare().min(other.guaranteed_spare());
        }
        if self.length != other.length {
            self.length = None;
        }
        if self.capacity != other.capacity {
            self.capacity = None;
            self.spare = 0;
        }
        self.refs.extend(other.refs.iter().cloned());
        self.conditional.extend(other.conditional.iter().cloned());
        self.targets.extend(&other.targets);
        self.callable |= other.callable;
        self.opaque_callable |= other.opaque_callable;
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
    fn mark_alternatives(&mut self, other: &Self, left: &BTreeMap<Origin, u8>, right: &BTreeMap<Origin, u8>) {
        // Large inline arrays have a lazy whole-array identity instead of a
        // reference for every element. Selecting a different array can lose it.
        if self.opaque != other.opaque {
            for (shape, other_life) in [(&self.opaque, right), (&other.opaque, left)] {
                if let Some((site, slot, path)) = shape {
                    let owner = Origin::Opaque(*site, *slot, path.clone());
                    if other_life.get(&owner).is_some_and(|life| life & LIVE != 0) {
                        self.conditional.insert(owner);
                    }
                }
            }
        }
        for owner in self.refs.difference(&other.refs) {
            if right.get(owner).is_some_and(|life| life & LIVE != 0) {
                self.conditional.insert(owner.clone());
            }
        }
        for owner in other.refs.difference(&self.refs) {
            if left.get(owner).is_some_and(|life| life & LIVE != 0) {
                self.conditional.insert(owner.clone());
            }
        }
        if !self.fields.is_empty() || !other.fields.is_empty() {
            let empty = Value::default();
            for (key, field) in &mut self.fields {
                field.mark_alternatives(other.fields.get(key).unwrap_or(&empty), left, right);
            }
            for (key, field) in &other.fields {
                if !self.fields.contains_key(key) {
                    self.fields.entry(key.clone()).or_default().mark_alternatives(field, left, right);
                }
            }
        }
    }
    fn join_alternatives(&mut self, other: &Self, left: &BTreeMap<Origin, u8>, right: &BTreeMap<Origin, u8>) {
        self.mark_alternatives(other, left, right);
        self.join(other);
    }
    fn proven_read(&self, owner: &Origin, versions: &ReadVersions) -> bool {
        self.read_versions.as_ref().and_then(|v| v.get(owner))
            .is_some_and(|v| versions.get(owner) == Some(v))
    }

    // A proof belongs to the selected header. A child carrying the same
    // allocation independently still needs its own proof for a deep read.
    fn all_reads_proven(&self, owner: &Origin, versions: &ReadVersions) -> bool {
        !self.array_owners.contains(owner)
            && (!self.refs.contains(owner) || self.proven_read(owner, versions))
            && self.fields.values().all(|field| field.all_reads_proven(owner, versions))
    }

    fn joined_reads(&self, other: &Self, left: &StateLife, right: &StateLife,
                    merged: &mut ReadVersions) -> Option<std::rc::Rc<ReadVersions>> {
        if self.unknown || other.unknown || (self.read_versions.is_none()
            && other.read_versions.is_none() && self.refs == other.refs) {
            return None;
        }
        let mut proof = ReadVersions::new();
        for owner in self.refs.union(&other.refs) {
            if !matches!(owner, Origin::Owned(..)) { continue; }
            let dead = |state: &StateLife| state.life.get(owner).is_some_and(|bits| bits & DEAD != 0);
            if !dead(left) && !dead(right) { continue; }
            let safe = |v: &Self, state: &StateLife| !v.refs.contains(owner)
                || state.life.get(owner).is_some_and(|bits| bits & (DEAD | LIVE) == LIVE)
                || v.proven_read(owner, state.versions);
            if safe(self, left) && safe(other, right) {
                let version = *merged.entry(owner.clone()).or_default();
                if version < u32::MAX { proof.insert(owner.clone(), version); }
            }
        }
        (!proof.is_empty()).then(|| std::rc::Rc::new(proof))
    }

    fn join_selected(&mut self, other: &Self, left: &StateLife, right: &StateLife,
                     versions: &mut ReadVersions) {
        let proof = self.joined_reads(other, left, right, versions);
        self.join_alternatives(other, left.life, right.life);
        self.read_versions = proof;
    }

    fn owned_origins(&self, into: &mut BTreeSet<Origin>, definite: bool) {
        if !definite || !self.view {
            into.extend(self.array_owners.iter().cloned());
            if let Some((site, slot, path)) = &self.opaque {
                let owner = Origin::Opaque(*site, *slot, path.clone());
                if !definite || !self.conditional.contains(&owner) {
                    into.insert(owner);
                }
            }
            for owner in &self.refs {
                if matches!(owner, Origin::Owned(..) | Origin::Opaque(..))
                    && (!definite || !self.conditional.contains(owner))
                {
                    into.insert(owner.clone());
                }
            }
        }
        for field in self.fields.values() {
            field.owned_origins(into, definite);
        }
    }
    /// Constant-context results are emitted as static Odin data. Keep their
    /// field and callback shape, but discard the evaluator's scratch identities.
    fn make_static(&mut self) {
        if !self.refs.is_empty() {
            self.refs = BTreeSet::from([Origin::Static]);
        }
        self.read_versions = None;
        self.locations.clear();
        self.conditional.clear();
        self.array_owners.clear();
        self.opaque = None;
        for field in self.fields.values_mut() {
            field.make_static();
        }
    }
    fn contains_unknown(&self) -> bool {
        self.unknown || self.fields.values().any(Self::contains_unknown)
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
        into.extend(self.array_owners.iter().cloned());
        into.extend(self.refs.iter().cloned());
        for value in self.fields.values() {
            value.origins(into);
        }
    }
}

// Two consecutive stores to the very same runtime slot overwrite each other.
#[derive(Clone, Debug, PartialEq, Eq)]
struct PriorArrayCells {
    next_target: Ref,
    owner: Origin,
    cells: Vec<(Location, Value)>,
}

struct StateLife<'a> {
    life: &'a BTreeMap<Origin, u8>,
    versions: &'a ReadVersions,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct State {
    // Value of the frame's repeat-tested input on this path, if still known.
    branch_value: Option<bool>,
    // Start a counter only for owners that need a read proof. At joins take
    // the maximum so that a retirement on either arm invalidates older copies,
    // including headers already evaluated as arguments or indexing operands.
    read_versions: ReadVersions,
    prior_array: Option<Box<PriorArrayCells>>,
    has_array_owners: bool,
    exact_range: bool,
    range_indices: BTreeMap<Ref, i128>,
    env: BTreeMap<Ref, Value>,
    aliases: BTreeMap<Ref, BTreeSet<Location>>,
    temporaries: BTreeMap<Ref, BTreeSet<Origin>>,
    collections: BTreeMap<Ref, Value>,
    life: BTreeMap<Origin, u8>,
    named_owners: BTreeMap<Origin, Ref>,
    // Growth can transfer a named header's cleanup obligation even when its
    // old backing might still be physically live. Keep liveness independent.
    grown_inputs: BTreeMap<Origin, Origin>,
    // Successful growth through a nullable pointer implies its parent existed.
    allocation_parents: BTreeMap<Origin, Origin>,
    // One witnessed explicit cleanup per owner for source diagnostics.
    releases: BTreeMap<Origin, Ref>,
    deferred: Vec<Ref>,
    stopped: bool,
    heap: BTreeMap<Location, Value>,
    initial_cells: BTreeMap<Location, Value>,
    written: BTreeSet<Location>,
    definitely_written: BTreeSet<Location>,
    opaque_calls: BTreeSet<Ref>,
    opaque_types: BTreeMap<Origin, Type>,
}
impl State {
    fn record_growth(&mut self, old: &Origin, new: &Origin) {
        for replacement in self.grown_inputs.values_mut() {
            if replacement == old { *replacement = new.clone(); }
        }
        if matches!(old, Origin::Input(..)) { self.grown_inputs.insert(old.clone(), new.clone()); }
    }

    // Keep the lifetime bits for cleanup and ownership transfer independent
    // of read proofs. Repeated releases matter even if the bits do not change.
    fn set_released(&mut self, owner: &Origin, life: u8) -> Option<u8> {
        if let Some(version) = self.read_versions.get_mut(owner) {
            *version = version.saturating_add(1);
        }
        self.life.insert(owner.clone(), life)
    }

    fn join(&mut self, other: &Self) {
        self.join_values(other, &mut [], &[]);
    }

    fn join_values(&mut self, other: &Self, selected: &mut [Value], alternatives: &[Value]) {
        if self.branch_value != other.branch_value {
            self.branch_value = None;
        }
        self.prior_array = None;
        self.grown_inputs.retain(|old, new| other.grown_inputs.get(old) == Some(new));
        self.has_array_owners |= other.has_array_owners;
        self.stopped &= other.stopped;
        self.allocation_parents.retain(|child, parent| {
            other.life.get(child).is_none_or(|life| life & LIVE == 0)
                || other.allocation_parents.get(child) == Some(parent)
        });
        for (child, parent) in &other.allocation_parents {
            if self.life.get(child).is_none_or(|life| life & LIVE == 0) {
                self.allocation_parents.insert(child.clone(), parent.clone());
            }
        }
        self.range_indices.retain(|name, value| other.range_indices.get(name) == Some(value));
        for (owner, name) in &other.named_owners {
            self.named_owners.entry(owner.clone()).or_insert(*name);
        }
        for (owner, site) in &other.releases {
            self.releases.entry(owner.clone()).or_insert(*site);
        }
        for (root, owners) in &other.temporaries {
            self.temporaries
                .entry(*root)
                .or_default()
                .extend(owners.iter().cloned());
        }
        for (root, value) in &other.collections {
            self.collections.entry(*root).or_default().join(value);
        }
        for (name, locations) in &other.aliases {
            self.aliases
                .entry(*name)
                .or_default()
                .extend(locations.iter().cloned());
        }
        let left = StateLife { life: &self.life, versions: &self.read_versions };
        let right = StateLife { life: &other.life, versions: &other.read_versions };
        let mut versions = self.read_versions.clone();
        for (owner, version) in &other.read_versions {
            let merged = versions.entry(owner.clone()).or_default();
            *merged = (*merged).max(*version);
        }
        for (value, alternative) in selected.iter_mut().zip(alternatives) {
            value.join_selected(alternative, &left, &right, &mut versions);
        }
        // Conditional defers cannot be represented as unconditional cleanup.
        for entry in &other.deferred {
            if !self.deferred.contains(entry) {
                self.deferred.push(*entry);
            }
        }
        let keys = self
            .heap
            .keys()
            .chain(other.heap.keys())
            .cloned()
            .collect::<BTreeSet<_>>();
        for (location, entry) in &other.initial_cells {
            self.initial_cells.entry(location.clone()).or_insert_with(|| entry.clone());
        }
        let merged = keys
            .into_iter()
            .map(|key| {
                let initial = self.initial_cells.get(&key);
                let mut value = heap::before_write(self, &key, initial);
                let alternative = heap::before_write(other, &key, initial);
                // An address-taken local has its authoritative header here.
                // A wildcard heap cell may summarize multiple physical slots.
                if matches!(key.owner, Origin::Stack(_)) && key.path == ["^"] {
                    value.join_selected(&alternative, &left, &right, &mut versions);
                } else {
                    value.join_alternatives(&alternative, &self.life, &other.life);
                }
                (key, value)
            })
            .collect();
        // before_write can fall back to an environment binding. Compute the
        // heap merge above while both environments still describe their own arm.
        for (key, value) in &other.env {
            let previous = self.env.entry(*key).or_default();
            previous.join_selected(value, &left, &right, &mut versions);
        }
        self.read_versions = versions;
        self.heap = merged;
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

        self.written.extend(other.written.iter().cloned());
        self.definitely_written
            .retain(|location| other.definitely_written.contains(location));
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
    Break(Ref),
    Continue(Ref),
    Fallthrough,
    Stop,
}
enum StorageUse {
    Read,
    Cleanup,
    Return(usize),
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
    grown_inputs: BTreeMap<Origin, Origin>,
    conflicts: BTreeSet<(Origin, Origin)>,
    escaped_life: BTreeMap<Origin, u8>,
    pointer_preconditions: BTreeSet<Origin>,
    pointer_conditions: BTreeSet<Origin>,
    callback_conditions: BTreeSet<Origin>,
    invoked_callbacks: BTreeSet<Origin>,
    terminates: bool,
}

impl Summary {
    // A local allocation exported in just one slot exists for the caller
    // exactly when it receives that slot. If another result, out parameter
    // or heap cell can expose it too, keep each slot's conditional identity.
    fn project_local_ownership(&mut self) {
        fn count(value: &Value, seen: &mut BTreeSet<Origin>, shared: &mut BTreeSet<Origin>, repeated: bool) {
            let opaque = value.opaque.as_ref().map(|(r, i, p)| Origin::Opaque(*r, *i, p.clone()));
            for owner in value.refs.iter().chain(opaque.iter()) {
                if matches!(owner, Origin::Owned(..) | Origin::Opaque(..)) && (!seen.insert(owner.clone()) || repeated) {
                    shared.insert(owner.clone());
                }
            }
            for (key, field) in &value.fields {
                // One wildcard can describe several different element headers.
                let multiple = key == "[]" && value.refs.is_empty() && value.length != Some(1);
                count(field, seen, shared, repeated || multiple);
            }
        }
        fn project(value: &mut Value, shared: &BTreeSet<Origin>) {
            value.conditional.retain(|owner| !matches!(owner, Origin::Owned(..) | Origin::Opaque(..)) || shared.contains(owner));
            for field in value.fields.values_mut() { project(field, shared); }
        }
        if self.escaped_life.is_empty() && self.opaque_types.is_empty() { return; }
        let mut seen = BTreeSet::new();
        let mut shared = BTreeSet::new();
        for value in self.results.iter().chain(self.writes.values()).chain(self.graph.values()) {
            count(value, &mut seen, &mut shared, false);
        }
        for value in self.results.iter_mut().chain(self.writes.values_mut()).chain(self.graph.values_mut()) {
            project(value, &shared);
        }
    }
}
#[derive(Clone)]
struct Frame {
    procedure: Ref,
    branch_input: Option<Ref>,
    result_names: Vec<Option<Ref>>,
    bindings: Substitutions,
    steps: usize,
    initial_generation: usize,
    truncated: bool,
    uncertain: usize,
    reads: BTreeSet<Origin>,
    conflicts: BTreeSet<(Origin, Origin)>,
    pointer_preconditions: BTreeSet<Origin>,
    pointer_conditions: BTreeSet<Origin>,
    callback_conditions: BTreeSet<Origin>,
    invoked_callbacks: BTreeSet<Origin>,
}

type EntryFacts = BTreeMap<Origin, (u8, u8)>;
type SummaryKey = (Ref, Substitutions, EntryFacts);

struct Check<'a, 'r> {
    r: &'r mut Resolver<'a>,
    mode: Mode,
    summaries: HashMap<SummaryKey, Summary>,
    scalar_proofs: HashMap<(Ref, Substitutions), bool>,
    callback_guards: BTreeMap<usize, HashSet<NodeId>>,
    active: HashSet<SummaryKey>,
    issues: BTreeMap<(Ref, bool, String), Json>,
    gaps: BTreeSet<(Ref, String)>,
    roots: BTreeSet<Ref>,
    type_shapes: HashMap<Type, bool>,
    exclusive_append_locals: HashMap<Ref, bool>,
    private_accumulators: HashMap<Ref, bool>,
    generation: usize,
    estimates: HashMap<SummaryKey, Summary>,
    recursive: BTreeSet<Ref>,
    entries: Vec<EntryFacts>,
    entry_defaults: Vec<u8>,
    input_types: Vec<Vec<Type>>,
    schemas: HashSet<Type>,
}

#[derive(Default)]
pub(crate) struct Proofs {
    pub instances: BTreeMap<Ref, Vec<Substitutions>>,
    pub callback_guards: BTreeMap<usize, HashSet<NodeId>>,
}

impl Proofs {
    /// A generic instance can only be consumed with its exact substitutions.
    pub(crate) fn checked_monomorphic(&self, procedure: Ref) -> bool {
        self.instances.get(&procedure).is_some_and(|instances| instances.iter().any(|bindings| bindings.is_empty()))
    }
}

pub(crate) struct Analysis {
    pub diagnostics: Vec<Json>,
    pub proofs: Proofs,
}

/// Proofs about a specific procedure body cannot be reused for a runtime
/// callback, an overload, or a declaration selected by a generic condition.
fn direct_procedure(r: &mut Resolver<'_>, callee: Ref) -> Option<Ref> {
    let symbol = &r.symbols[r.symbol(callee)?];
    if !symbol.constant || symbol.parameter { return None; }
    let target = Ref { node: symbol.value?, ..symbol.reference };
    let source = &r.sources[target.file];
    if source.node(target.node).kind != "Procedure"
        || source.ancestors(target.node).any(|id| matches!(source.node(id).kind.as_str(), "When" | "CompileSwitch"))
        || r.candidates(callee).as_slice() != [target] { return None; }
    Some(target)
}

pub(crate) fn generic_slots(root: Ref, r: &mut Resolver<'_>) -> BTreeSet<String> {
    let sources = r.sources;
    let source = &sources[root.file];
    let mut names = crate::specialization::parameters(root, r)
        .into_iter()
        .map(|(name, _, _)| name)
        .collect::<BTreeSet<_>>();
    if let Some(signature) = source.role(root.node, "type") {
        for node in source.descendants(signature) {
            if source.node(node).kind == "PolyType"
                && !source
                    .ancestors(node)
                    .any(|parent| source.node(parent).kind == "Procedure" && parent != root.node)
            {
                names.insert(source.names.get(source.node(node).name).to_string());
            }
        }
    }
    // A constant value whose declared fn type carries the checked callback
    // contract needs no identity-specific memory proof. Type/value slots that
    // can select other body behavior remain guarded.
    if let Some(signature) = source.role(root.node, "type") {
        for (name, annotation) in r.fields(
            Ref {
                node: signature,
                ..root
            },
            "params",
        ) {
            if annotation.is_some_and(|at| r.type_of(at).pure_callable()) {
                names.remove(name.trim_start_matches('$'));
            }
        }
    }
    // A nested literal can capture a polymorphic type from its enclosing body.
    // Its executable instances inherit those substitutions, rather than being
    // checked as an unresolved standalone root.
    if let Some(parent) = source
        .ancestors(root.node)
        .find(|node| source.node(*node).kind == "Procedure")
    {
        names.extend(generic_slots(
            Ref {
                node: parent,
                ..root
            },
            r,
        ));
    }
    names
}

/// A small universal proof avoids naming caller-private types in generic
/// scalar readers. No lifetime can end and no pointer can be manufactured:
/// only typed selectors/header queries over valid inputs are executable here.
/// More expressive bodies still require the exact concrete proof inventory.
pub(crate) fn readonly_template(
    root: Ref,
    r: &mut Resolver<'_>,
) -> Option<(BTreeSet<String>, BTreeSet<String>)> {
    let source = &r.sources[root.file];
    let signature = source.role(root.node, "type")?;
    let body = source.role(root.node, "body")?;
    let mut parameters = BTreeSet::new();
    for role in ["params", "results"] {
        let fields = source.role(signature, role)?;
        for field in &source.node(fields).children {
            if source.role(*field, "default").is_some() && !crate::caller_metadata::automatic(source, *field) {
                return None;
            }
            if role == "params" {
                parameters.extend(
                    source
                        .group(*field, "names")
                        .iter()
                        .map(|n| source.text(*n).to_owned()),
                );
            }
        }
    }
    // Only parameter projections, literals, scalar operators and native header
    // queries are independent of the exact instantiation. The emitted guard
    // checks each selector's base and each operator's operands at specialization.
    let mut records = BTreeSet::new();
    let mut scalars = BTreeSet::new();
    for node in source.descendants(body).collect::<Vec<_>>() {
        let s = &r.sources[root.file];
        let n = s.node(node);
        match n.kind.as_str() {
            "Block" | "Return" | "ExpressionStatement" | "Literal" | "Paren" => {}
            "Ident"
                if parameters.contains(s.text(node))
                    || n.parent.is_some_and(|p| {
                        s.role(p, "field") == Some(node) || s.role(p, "callee") == Some(node)
                    }) => {}
            "Selector" => {
                let base = s.role(node, "expr")?;
                if !matches!(s.node(base).kind.as_str(), "Ident" | "Selector") {
                    return None;
                }
                records.insert(s.text(base).to_owned());
            }
            "Unary" | "Binary" => {
                if n.kind == "Unary" && !matches!(n.op.as_str(), "+" | "-" | "!" | "~") {
                    return None;
                }
                let roles: &[&str] = if n.kind == "Unary" {
                    &["expr"]
                } else {
                    &["left", "right"]
                };
                for role in roles {
                    let operand = s.role(node, role)?;
                    match s.node(operand).kind.as_str() {
                        "Ident" | "Selector" => {
                            scalars.insert(s.text(operand).to_owned());
                        }
                        "Literal" | "Binary" | "Unary" | "Call" => {}
                        _ => return None,
                    }
                }
            }
            "Call"
                if crate::purity::builtin_call(r, Ref { node, ..root })
                    .is_some_and(|name| matches!(name.as_str(), "len" | "cap")) => {}
            _ => return None,
        }
    }
    Some((records, scalars))
}

pub(crate) fn analyze(
    r: &mut Resolver<'_>,
    mode: Mode,
    plan: Option<&crate::evaluation::Plan>,
) -> Result<Analysis> {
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
                .filter(|(i, n)| {
                    n.kind == "Procedure"
                        && n.data["pure"] == true
                        && plan.is_none_or(|plan| plan.emits(s, NodeId(*i)))
                })
                .map(move |(i, _)| Ref {
                    file,
                    node: NodeId(i),
                })
        })
        .collect::<BTreeSet<_>>();
    crate::profile::count("fn_safety.roots", roots.len() as u64);
    if roots.is_empty() {
        return Ok(Analysis {
            diagnostics: vec![],
            proofs: Proofs::default(),
        });
    }
    // Callback signatures can introduce a polymorphic result name without a
    // lexical parameter symbol in the outer body. Include those slots too;
    // otherwise the unspecialized template would be checked as another root.
    let slots = roots
        .iter()
        .map(|root| (*root, generic_slots(*root, r)))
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
    // A callback literal can be specialized by a call to its enclosing proc,
    // even when the callback is only ever passed as a constant argument.
    // Only inherit slots that resolve to the same lexical symbol in both bodies.
    let mut captured = BTreeMap::<Ref, Vec<Ref>>::new();
    for &root in &generic {
        let source = &r.sources[root.file];
        let Some(body) = source.role(root.node, "body") else {
            continue;
        };
        for owner in source
            .ancestors(root.node)
            .filter(|n| source.node(*n).kind == "Procedure")
        {
            let Some(parent_body) = source.role(owner, "body") else {
                continue;
            };
            if slots[&root].iter().all(|name| {
                let inner = r.lookup(Ref { node: body, ..root }, name);
                inner.is_some()
                    && inner
                        == r.lookup(
                            Ref {
                                node: parent_body,
                                ..root
                            },
                            name,
                        )
            }) {
                captured
                    .entry(Ref {
                        node: owner,
                        ..root
                    })
                    .or_default()
                    .push(root);
            }
        }
        if let Some(plan) = plan {
            let mut bindings = Substitutions::new();
            for name in &slots[&root] {
                if let Some(binding) = r
                    .lookup(Ref { node: body, ..root }, name)
                    .and_then(|i| plan.bindings.get(&(r.symbols[i].reference, name.clone())))
                    .filter(|binding| binding.value.is_none() && concrete(&binding.typ))
                {
                    bindings.insert(name.clone(), binding.typ.clone());
                }
            }
            if bindings.len() == slots[&root].len() {
                entries.push((root, bindings));
            }
        }
    }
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
        .filter(|(_, s)| !generic.is_empty() && s.thor && !s.excluded && !s.shared_native)
        .flat_map(|(file, s)| {
            s.nodes
                .iter()
                .enumerate()
                .filter(|(i, n)| {
                    n.kind == "Call" && plan.is_none_or(|plan| plan.emits(s, NodeId(*i)))
                })
                .map(move |(i, _)| Ref {
                    file,
                    node: NodeId(i),
                })
        })
        .collect::<Vec<_>>();
    for call in calls {
        // Native pmap instantiates the callback from its job element even if
        // an ordinary proc is the caller and never calls that callback directly.
        if let Some(callback) = crate::parallelcompile::callback(r, call, &Substitutions::new()) {
            if generic.contains(&callback.procedure) && callback.bindings.values().all(concrete) {
                entries.push((callback.procedure, callback.bindings));
            }
        }
        let Some(callee) = r.sources[call.file]
            .role(call.node, "callee")
            .map(|node| Ref { node, ..call })
        else {
            continue;
        };
        if !r
            .candidates(callee)
            .iter()
            .any(|target| generic.contains(target) || captured.contains_key(target))
        {
            continue;
        }
        for plan in r.call_plans(call, &Substitutions::new()) {
            if let Some(children) = captured.get(&plan.procedure) {
                for &child in children {
                    let inherited = plan
                        .bindings
                        .iter()
                        .filter(|(n, _)| slots[&child].contains(*n))
                        .map(|(n, t)| (n.clone(), t.clone()))
                        .collect();
                    entries.push((child, inherited));
                }
            }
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
        mode,
        summaries: HashMap::new(),
        scalar_proofs: HashMap::new(),
        callback_guards: BTreeMap::new(),
        active: HashSet::new(),
        issues: BTreeMap::new(),
        gaps: BTreeSet::new(),
        roots,
        type_shapes: HashMap::new(),
        exclusive_append_locals: HashMap::new(),
        private_accumulators: HashMap::new(),
        generation: 0,
        estimates: HashMap::new(),
        recursive: BTreeSet::new(),
        entries: vec![],
        entry_defaults: vec![],
        input_types: vec![],
        schemas: HashSet::new(),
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
            check.schemas.clear();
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
            && !generic.contains(&root)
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
    let mut proofs = Proofs::default();
    for ((procedure, bindings, entry), summary) in &check.summaries {
        if check.roots.contains(procedure)
            && entry.is_empty()
            && summary.complete
            && plan.is_none_or(|plan| {
                bindings
                    .values()
                    .all(|typ| plan.emits_type(typ, check.r.sources))
            })
        {
            let instances = proofs.instances.entry(*procedure).or_default();
            if !instances.contains(bindings) {
                instances.push(bindings.clone());
            }
        }
    }
    proofs.callback_guards = check.callback_guards;
    let mut diagnostics = check.issues.into_values().collect::<Vec<_>>();
    if mode == Mode::Off {
        // Filtering unchecked diagnostics must never manufacture evidence
        // for an explicit ownership contract in the same compilation.
        if !diagnostics.is_empty() || !check.gaps.is_empty() {
            proofs.instances.clear();
        }
        diagnostics.retain(|d| d["code"] == "thor/fn-owner-cleanup");
        check.gaps.clear();
    }
    for (at, message) in check.gaps {
        let source = &check.r.sources[at.file];
        let mut error = Error::at(source, source.node(at.node).span,
            format!("fn safety: cannot prove {message}. This incomplete check must be resolved for a checked fn; make ownership explicit or use proc."));
        error.diagnostics[0]["type"] = json!(if mode == Mode::Strict {
            "error"
        } else {
            "info"
        });
        error.diagnostics[0]["code"] = json!("thor/fn-safety-unverified");
        diagnostics.extend(error.diagnostics);
    }
    if diagnostics.iter().any(|d| d["type"] == "error") {
        let mut error = Error::new("fn safety checking rejected this program");
        error.diagnostics = diagnostics;
        return Err(error);
    }
    Ok(Analysis {
        diagnostics,
        proofs,
    })
}

impl Check<'_, '_> {
    fn checked_shape(&mut self, typ: &Type, at: Ref, depth: usize) {
        if typ.is_unknown() {
            self.gap(at, "a memory-relevant value has an unresolved type");
            return;
        }
        if !self.schemas.insert(typ.clone()) {
            return;
        }
        if depth > 24 {
            self.gap(at, "the memory-layout proof exceeds the type-depth budget");
            return;
        }
        if let Some(elem) = typ.element() {
            self.checked_shape(elem, at, depth + 1);
        }
        match typ.storage_shape() {
            Type::Map { .. } | Type::Set(_) => {
                self.gap(at, "map/set storage has no checked fn ownership contract")
            }
            Type::Scalar { name, .. }
                if matches!(
                    name.as_str(),
                    "rawptr" | "any" | "cstring" | "cstring16" | "string16"
                ) =>
            {
                self.gap(
                    at,
                    "untyped or non-UTF8 pointer storage has no checked fn ownership contract",
                )
            }
            Type::Struct(owner) | Type::Record(owner, _) => {
                let fields = self.r.record_fields(typ);
                let node = &self.r.sources[owner.file];
                if node.node(owner.node).op == "raw_union" {
                    self.gap(at, "overlapping raw-union fields have no independent ownership or active-member proof");
                    return;
                }
                let prefix = node.text(owner.node).split('{').next().unwrap_or("");
                let custom = prefix.contains("#packed")
                    || prefix.contains("#align")
                    || node.node(owner.node).op == "packed";
                if custom
                    && fields
                        .iter()
                        .any(|(_, t)| self.reference_type(t, 0) || self.contains_callback(t, 0))
                {
                    self.gap(
                        at,
                        "custom-aligned reference fields need a verified aligned-access contract",
                    );
                }
                for (name, typ) in fields {
                    if name != "_" {
                        self.checked_shape(&typ, at, depth + 1);
                    }
                }
            }
            Type::Anonymous(fields) => {
                for (name, typ) in fields {
                    if name != "_" {
                        self.checked_shape(typ, at, depth + 1);
                    }
                }
            }
            Type::Union(..) => {
                for typ in self.r.union_variants(typ) {
                    self.checked_shape(&typ, at, depth + 1);
                }
            }
            _ => {}
        }
    }

    fn argument_name(&self, arg: Ref) -> Option<Ref> {
        if self.kind(arg) == "FieldValue" { self.role(arg, "field") } else { None }
    }

    fn argument_value(&self, arg: Ref) -> Ref {
        if self.kind(arg) == "FieldValue" { self.role(arg, "value").unwrap_or(arg) } else { arg }
    }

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
        if self.kind(at) == "Unary" && self.r.sources[at.file].node(at.node).op == "&" {
            if let Some(inner) = self.role(at, "expr") {
                return self.symbol(inner);
            }
        }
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
    // Result defaults run in the signature's scope. Their literal backing is
    // still live when the generated fn epilogue promotes the result.
    fn promoted_default_literal(&self, origin: &Origin) -> bool {
        let Origin::Stack(site) = origin else { return false };
        if self.kind(*site) != "Compound" { return false; }
        let source = &self.r.sources[site.file];
        let mut child = site.node;
        for parent in source.ancestors(child) {
            match source.node(parent).kind.as_str() {
                "Paren" | "Compound" | "FieldValue" => child = parent,
                "Field" if source.role(parent, "default") == Some(child) => {
                    let Some(list) = source.node(parent).parent else { return false };
                    let Some(signature) = source.node(list).parent else { return false };
                    return source.role(signature, "results") == Some(list)
                        && source.node(signature).parent.is_some_and(|p| source.node(p).data["pure"] == true);
                }
                _ => return false,
            }
        }
        false
    }

    fn declared_result_type(&mut self, signature: Ref, index: usize, bindings: &Substitutions) -> Type {
        if let Some((_, Some(annotation))) = self.r.fields(signature, "results").get(index) {
            return self.r.specialized_type(*annotation, bindings);
        }
        let source = &self.r.sources[signature.file];
        if let Some(list) = source.role(signature.node, "results") {
            let mut offset = index;
            for field in &source.node(list).children {
                if source.node(*field).kind != "Field" { continue; }
                let count = source.group(*field, "names").len().max(1);
                if offset < count {
                    if let Some(node) = source.role(*field, "default") {
                        return self.r.specialized_type(Ref { node, ..signature }, bindings).defaulted();
                    }
                    break;
                }
                offset -= count;
            }
        }
        Type::Unknown
    }
    fn typ(&mut self, at: Ref, frame: &Frame) -> Type {
        self.context_type(at, frame, 0)
    }
    fn context_type(&mut self, at: Ref, frame: &Frame, depth: usize) -> Type {
        let typ = self.r.specialized_type(at, &frame.bindings);
        if typ.is_unknown() && depth <= 24 {
            if self.kind(at) == "Ident" {
                let definition = self.symbol(at);
                if definition != at {
                    let declared = self.context_type(definition, frame, depth + 1);
                    if declared.resolved() {
                        return declared;
                    }
                }
            }
            if self.kind(at) == "Ident" {
                let source = &self.r.sources[at.file];
                if let Some(declaration) = source
                    .node(at.node)
                    .parent
                    .filter(|parent| source.node(*parent).kind == "Declaration")
                {
                    let names = self.group(
                        Ref {
                            node: declaration,
                            ..at
                        },
                        "names",
                    );
                    let values = self.group(
                        Ref {
                            node: declaration,
                            ..at
                        },
                        "values",
                    );
                    if values.len() == names.len() {
                        if let Some(index) = names.iter().position(|name| *name == at) {
                            return self.context_type(values[index], frame, depth + 1);
                        }
                    } else if let [call] = values.as_slice() {
                        if self.kind(*call) == "Call" {
                            if let Some(index) = names.iter().position(|name| *name == at) {
                                let result =
                                    self.r.specialized_result(*call, index, &frame.bindings);
                                if result.resolved() {
                                    return result;
                                }
                            }
                        }
                    }
                }
            }
            if self.kind(at) == "Call" && crate::parallelcompile::is_call(self.r, at) {
                if let Some(typ) = self.pmap_type(at, frame) {
                    return typ;
                }
            }
            if matches!(self.kind(at), "Index" | "Slice" | "Selector" | "Deref") {
                if let Some(base) = self.role(at, "expr") {
                    let base = self.context_type(base, frame, depth + 1);
                    match self.kind(at) {
                        "Index" | "Deref" => {
                            if let Some(elem) = base.element() {
                                return elem.clone();
                            }
                        }
                        "Slice" => {
                            if let Some(elem) = base.element() {
                                return Type::Slice(Box::new(elem.clone()));
                            }
                        }
                        "Selector" => {
                            if let Some(field) = self.role(at, "field") {
                                let name = self.text(field).to_owned();
                                return self.r.member_type(&base, &name);
                            }
                        }
                        _ => {}
                    }
                }
            }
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
        if typ.resolved() || depth > 24 || !matches!(self.kind(at), "Compound" | "Binary" | "Unary")
        {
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
        while self.kind(parent) == "Paren" {
            child = parent;
            let Some(owner) = self.r.sources[at.file].node(parent.node).parent else {
                return typ;
            };
            parent = Ref { node: owner, ..at };
        }
        if matches!(
            self.kind(parent),
            "SwitchExpr" | "CompileSwitchExpr" | "SwitchResults" | "Ternary" | "WhenExpr"
        ) {
            let signature = self.role(frame.procedure, "type");
            if let Some(Some(target)) =
                crate::fallbacks::contextual_targets(self.r, child, 1, signature).first()
            {
                return self.context_type(*target, frame, depth + 1);
            }
        }
        if self.kind(parent) == "Assignment" {
            if let Some(index) = self
                .group(parent, "rhs")
                .iter()
                .position(|value| *value == child)
            {
                if let Some(target) = self.group(parent, "lhs").get(index) {
                    return self.context_type(*target, frame, depth + 1);
                }
            }
        }
        if self.kind(parent) == "Declaration" {
            if let Some(annotation) = self.role(parent, "type") {
                return self.context_type(annotation, frame, depth + 1);
            }
        }
        if matches!(self.kind(parent), "Binary" | "Unary") {
            return self.context_type(parent, frame, depth + 1);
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
                return self.declared_result_type(signature, i, &frame.bindings);
            }
        }
        typ
    }
    fn gap(&mut self, at: Ref, message: &str) {
        self.generation += 1;
        self.gaps.insert((at, message.into()));
    }
    fn issue(&mut self, at: Ref, origin: Option<&Origin>, frame: &Frame, message: &str) {
        self.issue_with_release(at, origin, None, frame, message);
    }
    fn issue_with_release(&mut self, at: Ref, origin: Option<&Origin>, release: Option<Ref>,
                          frame: &Frame, message: &str) {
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
        let mut notes = Vec::new();
        if let Some(site) = release.filter(|site| *site != at) {
            notes.push(crate::purediagnostics::note(self.r.sources, site, "This cleanup released the storage."));
        }
        if let Some(
            Origin::Owned(origin, _) | Origin::Opaque(origin, _, _) | Origin::Stack(origin),
        ) = origin
        {
            notes.push(crate::purediagnostics::note(
                self.r.sources,
                *origin,
                "This storage originated here."
            ));
        }
        if !notes.is_empty() { error.diagnostics[0]["related"] = json!(notes); }
        self.issues
            .insert((at, false, message.into()), error.diagnostics.remove(0));
    }
    fn step(&mut self, at: Ref, frame: &mut Frame, state: &State, depth: usize) -> bool {
        frame.steps += 1;
        if self.generation.saturating_sub(frame.initial_generation) >= 16 {
            frame.truncated = true;
            return false;
        }
        if frame.steps > MAX_STEPS
            || state.life.len() + state.heap.len() + state.opaque_types.len() > MAX_FACTS
            || depth > MAX_DEPTH
        {
            self.gap(
                frame.procedure,
                "the bounded flow-analysis budget was reached",
            );
            frame.truncated = true;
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
        self.check_live(state, value, at, frame, StorageUse::Read);
    }
    fn result_label(&self, frame: &Frame, index: usize) -> String {
        frame.result_names.get(index).copied().flatten()
            .map(|name| format!("'{}'", self.text(name)))
            .unwrap_or_else(|| (index + 1).to_string())
    }
    fn check_live(&mut self, state: &State, value: &Value, at: Ref, frame: &mut Frame,
                  usage: StorageUse) {
        if state.stopped {
            return;
        }
        if value.contains_unknown() {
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
            if dead && !(matches!(usage, StorageUse::Read) && !state.read_versions.is_empty()
                && matches!(origin, Origin::Owned(..))
                && value.all_reads_proven(&origin, &state.read_versions)) {
                if value.refs.len() > 1
                    && state.life.get(&origin).is_some_and(|life| life & LIVE != 0)
                {
                    if let StorageUse::Return(index) = usage {
                        let label = self.result_label(frame, index);
                        self.gap(at, &format!("whether result {label} still refers to live storage after the branches join. Return separately from each branch to keep its owner and cleanup together"));
                    } else {
                        self.gap(at, "branch-dependent owner selection requires correlated liveness facts");
                    }
                } else {
                    let message = match usage {
                        StorageUse::Return(index) => {
                            let label = self.result_label(frame, index);
                            format!("cannot return result {label}: its storage was released on a reachable path")
                        }
                        StorageUse::Cleanup => "storage was already released on a reachable path before this cleanup".into(),
                        StorageUse::Read => "storage was released on a reachable path before this use".into(),
                    };
                    self.issue_with_release(at, Some(&origin), state.releases.get(&origin).copied(), frame, &message);
                }
            }
        }
    }
    fn valid_head(&mut self, state: &State, value: &Value, at: Ref, frame: &mut Frame) {
        self.check_head(state, value, at, frame, StorageUse::Read);
    }
    fn check_head(&mut self, state: &State, value: &Value, at: Ref, frame: &mut Frame, usage: StorageUse) {
        self.check_live(
            state,
            &Value {
                refs: value.refs.clone(),
                read_versions: value.read_versions.clone(),
                unknown: value.unknown,
                ..Value::default()
            },
            at,
            frame,
            usage,
        );
    }
    fn release(&mut self, state: &mut State, value: &Value, at: Ref, frame: &mut Frame) {
        // delete/free are shallow. Dangling child payloads do not make freeing
        // an otherwise live outer allocation an access to those payloads.
        self.check_head(state, value, at, frame, StorageUse::Cleanup);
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
            let life = if value.conditional.contains(origin) { DEAD | LIVE } else { DEAD };
            if state.set_released(origin, life) != Some(DEAD) {
                state.releases.insert(origin.clone(), at);
            }
        }
    }
    fn fresh(&mut self, state: &mut State, at: Ref, slot: usize) -> Value {
        let mut origin = Origin::Owned(at, slot);
        if state.exact_range && state.life.contains_key(&origin) {
            // Each visit represents a distinct concrete iteration. Old aliases
            // must retain their original lifetime, even after another make.
            for i in 1..=MAX_FACTS {
                let candidate = Origin::Owned(at, slot.saturating_add(i));
                if !state.life.contains_key(&candidate) {
                    origin = candidate;
                    break;
                }
            }
        }
        if state.life.contains_key(&origin) {
            self.gap(
                at,
                "repeated allocation at one loop/call site needs generation tracking",
            );
        }
        state.life.insert(origin.clone(), LIVE);
        state.releases.remove(&origin);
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

#[cfg(test)]
mod branch_alias_tests {
    use super::*;

    // A concrete path has one backing allocation per alias and one liveness
    // bit per allocation. It has no concept of an abstract join or uncertainty.
    #[derive(Clone, Copy, Debug)]
    struct Path {
        backing: [usize; 2],
        live: [bool; 2],
    }

    fn symbol(index: usize) -> Ref {
        Ref { file: 0, node: NodeId(index) }
    }

    fn owner(index: usize) -> Origin {
        Origin::Owned(symbol(index), 0)
    }

    impl Path {
        fn checker_state(self) -> State {
            let mut state = State::default();
            for (i, live) in self.live.into_iter().enumerate() {
                state.life.insert(owner(i), if live { LIVE } else { DEAD });
            }
            for (i, backing) in self.backing.into_iter().enumerate() {
                let value = Value { refs: BTreeSet::from([owner(backing)]), ..Value::default() };
                state.env.insert(symbol(2 + i), value);
            }
            state
        }
    }

    #[test]
    fn join_preserves_both_branch_aliases_and_lifetimes() {
        let mut paths = Vec::new();
        for x in 0..2 {
            for y in 0..2 {
                for a in [false, true] {
                    for b in [false, true] {
                        paths.push(Path { backing: [x, y], live: [a, b] });
                    }
                }
            }
        }
        // All 16 x 16 ordered pairs. Either arm may be the one that frees
        // an owner, and both aliases may designate that same owner.
        for left in &paths {
            for right in &paths {
                let mut joined = left.checker_state();
                joined.join(&right.checker_state());
                for i in 0..2 {
                    let safe = left.live[left.backing[i]] && right.live[right.backing[i]];
                    assert_eq!(readable(&joined, &joined.env[&symbol(2 + i)]), safe);
                }
                for path in [left, right] {
                    for i in 0..2 {
                        let backing = owner(path.backing[i]);
                        let refs = &joined.env[&symbol(2 + i)].refs;
                        assert!(refs.contains(&backing), "lost alias {i}: {left:?} / {right:?}");
                        let required = if path.live[i] { LIVE } else { DEAD };
                        assert_ne!(joined.life[&owner(i)] & required, 0,
                                   "lost lifetime of owner {i}: {left:?} / {right:?}");
                    }
                }
            }
        }
    }

    fn readable(state: &State, value: &Value) -> bool {
        let mut origins = BTreeSet::new();
        value.origins(&mut origins);
        origins.iter().all(|owner| state.life[owner] & DEAD == 0
            || value.all_reads_proven(owner, &state.read_versions))
    }

    #[test]
    fn nested_joins_and_intervening_releases_match_concrete_paths() {
        // Each bit is an independently chosen backing or lifetime in the
        // concrete branch. Probe copies both before and after a later release.
        let paths: Vec<_> = (0..8).map(|bits| Path {
            backing: [bits & 1, 0],
            live: [bits & 2 != 0, bits & 4 != 0],
        }).collect();
        for a in &paths {
            for b in &paths {
                let mut pair = a.checker_state();
                pair.join(&b.checker_state());
                let captured = pair.env[&symbol(2)].clone();
                for retired in 0..2 {
                    let mut later = pair.clone();
                    later.set_released(&owner(retired), DEAD);
                    let safe = [a, b].iter().all(|p| p.live[p.backing[0]] && p.backing[0] != retired);
                    assert_eq!(readable(&later, &captured), safe);
                    later.join(&pair);
                    assert_eq!(readable(&later, &captured), safe);
                    for c in &paths {
                        let mut triple = later.clone();
                        triple.join(&c.checker_state());
                        let selected = &triple.env[&symbol(2)];
                        assert_eq!(readable(&triple, selected), safe && c.live[c.backing[0]]);
                    }
                }
            }
        }
    }
}
