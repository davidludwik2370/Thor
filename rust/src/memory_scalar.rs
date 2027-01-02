//! Check a structural invariant over local values, live borrows and whole big
//! owners. Both arms and one loop iteration must preserve the invariant.
//! A failure here falls back to the ordinary path proof and its diagnostic.
use super::*;
#[path = "memory_formulas.rs"]
mod formulas;
#[path = "memory_cleanup.rs"]
mod cleanup;
#[path = "memory_sets.rs"]
mod sets;
#[path = "memory_text.rs"]
mod text;
#[path = "memory_selections.rs"]
mod selections;
#[path = "memory_closed_graph.rs"]
mod closed_graph;
#[path = "memory_permutations.rs"]
mod permutations;
#[path = "memory_arrays.rs"]
mod arrays;
#[path = "memory_libraries.rs"]
mod libraries;
#[path = "memory_deepclone.rs"]
mod deepclone;
#[path = "memory_basic.rs"]
mod basic;
#[path = "memory_results.rs"]
mod results;
#[path = "memory_materialized.rs"]
mod materialized;
#[path = "memory_alternatives.rs"]
mod alternatives;
#[path = "memory_collections.rs"]
mod collections;
#[path = "memory_comprehensions.rs"]
mod comprehensions;
#[path = "memory_numbers.rs"]
mod numbers;
#[path = "memory_big_owners.rs"]
mod big_owners;
#[path = "memory_numeric_collections.rs"]
mod numeric_collections;
#[path = "memory_return_views.rs"]
mod return_views;
#[path = "memory_nested.rs"]
mod nested;
#[path = "memory_transfers.rs"]
mod transfers;
#[path = "memory_read_plans.rs"]
mod read_plans;
#[path = "memory_records.rs"]
mod records;
#[path = "memory_regions.rs"]
mod regions;
#[path = "memory_parallel.rs"]
mod parallel;
#[path = "memory_groups.rs"]
mod groups;
#[path = "memory_private.rs"]
mod private;
#[path = "memory_jobs.rs"]
mod jobs;
#[path = "memory_batches.rs"]
mod batches;
#[path = "memory_worker_maps.rs"]
mod worker_maps;
#[path = "memory_inline.rs"]
mod inline;
#[path = "memory_flags.rs"]
mod flags;
use flags::{Facts, Flags};
#[path = "memory_helpers.rs"]
mod helpers;
#[path = "memory_io.rs"]
mod io;
#[path = "memory_labels.rs"]
mod labels;
#[path = "memory_raylib.rs"]
mod raylib;
#[path = "memory_ray_resources.rs"]
mod ray_resources;
use raylib::Window;

#[inline]
fn checker<'a, 's>(
    r: &'a Resolver<'s>,
    proc: Ref,
    procedures: &'a HashMap<Ref, Ref>,
    shapes: values::Shapes<'a, 's>,
    proofs: Option<&'a crate::fnsafety::Proofs>,
    startup: &startup::Startup,
    detailed: bool,
    coverage: &'a mut Coverage,
) -> Check<'a, 's> {
    Check {
        cleanup: coverage.audit_cleanup.then(cleanup::Audit::default),
        r,
        coverage,
        procedures,
        proofs,
        shapes,
        zero_records: HashMap::new(),
        read_plans: HashMap::new(),
        record_fields: HashMap::new(),
        read_only_records: HashMap::new(),
        atoms: HashMap::new(),
        sizes: HashMap::new(),
        entry: proc,
        window: Window::Cold,
        fps_on_exit: false,
        gap: None,
        calls: if detailed { vec![proc] } else { Vec::new() },
        raylib: startup.raylib,
        math: startup.math,
        thread: startup.thread,
        clock_or_rand: startup.clock_or_rand,
        helpers: helpers::Helpers::default(),
        private: private::Summaries::default(),
        flags: Flags::default(),
        fallthrough: true,
        active_helper: None,
        active_types: None,
        returns: Results::None,
        in_helper: false,
        promoted: HashSet::new(),
        switch_phase: None,
        loop_phases: Vec::new(),
        using_ray: false,
        pending_resets: 0,
        buffer_candidates: labels::Candidates::default(),
        uses_runtime: false,
        numbers: startup.numbers,
        registry: if startup.format { format::reviewed(r) } else { None },
        number_cleanups: HashSet::new(),
        cleanup_runs: HashMap::new(),
        numeric_formats: HashSet::new(),
        numeric_collections: Vec::new(),
        collection_results: Vec::new(),
        locals: HashMap::new(),
        declared: Vec::new(),
        deferred: HashSet::new(),
        has_sets: r.sets_enabled(),
        has_nested_arrays: false,
        views: return_views::Views::default(),
    }
}

// Use the same bounded private-storage proof during ordinary compilation.
// Hand the remaining structural budget back to the general contract checker.
pub(super) fn closed_partition(
    r: &Resolver<'_>,
    proc: Ref,
    procedures: &HashMap<Ref, Ref>,
    shapes: &mut values::Shapes<'_, '_>,
    failure: &mut Option<(Ref, &'static str)>,
) -> bool {
    let mut coverage = Coverage::default();
    let mut check = checker(
        r, proc, procedures, shapes.subproof(), None, &startup::Startup::default(),
        false, &mut coverage,
    );
    let ok = check.closed_partition(proc, 0);
    shapes.charge(&check.shapes);
    if !ok && shapes.exhausted.is_none() {
        *failure = check.private.callback_failure;
    }
    ok
}

pub(super) fn main(
    r: &Resolver<'_>,
    proc: Ref,
    procedures: &HashMap<Ref, Ref>,
    folded: &values::Folded,
    proofs: Option<&crate::fnsafety::Proofs>,
    startup: &mut startup::Startup,
    extra: &mut Option<Event>,
    detailed: bool,
    coverage: &mut Coverage,
    fresh_coverage: impl FnOnce() -> Coverage,
) -> bool {
    let mut check = checker(r, proc, procedures, values::Shapes::new(r, folded), proofs, startup, detailed, coverage);
    let s = &r.sources[proc.file];
    // Check exactly the conventional parameterless, resultless entry point.
    let Some(typ) = s.role(proc.node, "type") else {
        return false;
    };
    if s.role(typ, "results").is_some()
        || !s.role(typ, "params").is_some_and(|p| s.node(p).children.is_empty())
        || procedure_directive(s.text(proc.node))
    {
        return false;
    }
    let safe = s
        .role(proc.node, "body")
        .is_some_and(|n| {
            let body = Ref { node:n, ..proc };
            (s.text(n).contains("deepclone") && check.clone_graph(body))
                || (s.thor && s.text(n).contains("partition") && check.closed_partition(proc, 0))
                || check.stmt(body, 0)
        });

    // Try parameter-relative ownership with the *remaining* structural
    // budget. Never carry partial coverage from the previous attempt.
    if !safe && check.shapes.exhausted.is_none() {
        let mut independent = fresh_coverage();
        if ownership::verify(
            r, proc, procedures, &mut check.shapes, &mut independent, &mut check.gap,
            startup.shared, proofs,
        ) {
            startup.runtime(proc);
            *check.coverage = independent;
            return true;
        }
    }
    if safe {
        check.coverage.checked(proc);
        if let Some(audit)=check.cleanup.take() {
            check.coverage.cleanup_complete=audit.complete(&check);
        }
        if check.numbers {check.finish_numbers();}
    }
    if safe && check.uses_runtime {
        startup.runtime(proc);
    }
    *extra = check.gap;
    safe && matches!(check.window, Window::Cold | Window::Closed)
}

fn default_verb_format(s: &crate::ast::Source, fmt: NodeId, args: usize) -> bool {
    literal_format(s, fmt, args, &['v'])
}

fn literal_format(s: &crate::ast::Source, fmt: NodeId, args: usize, verbs: &[char]) -> bool {
    let text = s.text(fmt);
    s.node(fmt).kind == "Literal"
        && s.node(fmt).op == "string"
        && text.len() <= 4096
        && text.is_ascii()
        && text.split('\\').skip(1).all(|s| s.starts_with(['n', 't', 'r']))
        && text.matches('%').count() == args
        && text.split('%').skip(1).all(|p| p.starts_with(verbs))
}

fn procedure_directive(text: &str) -> bool {
    if !text.contains('#') {
        return false;
    }
    // The native checker validates placement. These directives only affect
    // switch exhaustiveness, inlining, loop order, staging or integer coercion.
    // A Runtime node must still discharge the full proof of its operand.
    crate::diagnosticcleanup::tokens(text).windows(2).any(|p| {
        p[0] == "#" && !matches!(p[1], "ro" | "mut" | "caller_expression" | "caller_location" | "partial" | "force_inline" | "any_int" | "hash" | "reverse" | "runtime" | "run" | "load" | "exists" | "switch")
            || p[0] == "f" && p[1].starts_with(['"', '`']) // A numeric format prefix such as :#08x cannot introduce a
                // directive. Keep every other # in an interpolation conservative.
                && p[1].split('#').skip(1).any(|suffix|!suffix.starts_with(|c:char|c.is_ascii_digit()))
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Local {
    Scalar,
    LiteralBool(NodeId, bool),
    NumericRowType(Ref),
    NumericCollection(usize),
    Array,
    ArrayOwner,
    ExclusiveJobs(usize),
    TaskData(Ref),
    Pool,
    Batch(Ref),
    MapRows(Ref, bool),
    JoinedHead, JoinedTail, RetiredHandles,
    MapWorker,
    MapInput,
    NestedArray(Ref), NestedView(Ref), NestedRecord(Ref), NestedOwner(Ref), BorrowedTarget,
    PendingTarget, LiveTarget, PendingImage, LiveImage, ReleasedRay, BorrowedImage, PixelView,
    ReleasedArray,
    ReleasedSlice,
    ReturnedView(usize),
    Element(Ref),
    PointerQueue,
    Record(Ref),
    RecordBorrow(Ref),
    RecordRoot(Ref),
    RecordView(Ref),
    RecordParam(Ref),
    RefinedRecord(Ref,Ref),
    RootPointer(Ref),
    RecordQueue(Ref,bool),
    Worker,
    SliceOwner,
    EmptyArena,
    LiveArena,
    ScopedArena,
    ArenaSlice,
    InlineZip,
    LiteralColumn,
    LiteralTexts,
    Buffer,
    Text,
    BorrowedCstring,
    CStringTable,
    Procedure,
    PureCallback(Ref),
    KnownCallback { binding: Ref, target: Ref },
    Materialized(Ref),
    RecordHeader(Ref),
    OwnedFields(Ref, NodeId),
    BorrowedRows(Ref),
    BorrowedRow(Ref),
    CallerLocation,
    LiteralRows(Ref),
    InlineRows,
    RowHeaders,
    PlainSet,
    Set(sets::Header),
    RetiredSet,
    SetKey,
    PlainMap,
    TextKeyMap,
    StaticWords,
    TextView,
    EmptyString,
    TextList(usize,usize),
    RetiredList,
    AllocatorSnapshot,
    InlineNumberType,
    ClosedType,
    ClosedRecord,
    ClosedSlice,
    TextMap,
    FrozenTextMap,
    MapHeaders,
    StringElements(Ref),
    SpentStrings,
    OwnedRows(Ref),
    WritableTable,
    NumericType,
    LocalType,
    StaticValue,
    OwnedText,
    Builder,
    TextParts,
    ReadError,
    Big,
    BigAddress(Ref),
    BigType(bool),
    LibraryBig,
    BorrowedBig,
    BorrowedLogical,
    ReleasedBig,
    BigFieldType(Ref),
    BigField(Ref, Ref), // field definition and current generation
    ShallowBig(Ref, Ref), // root owner and captured generation
    GrowingBig(bool), // element teardown registered after outer teardown
    EmptyNumbers,
    NumberMap(Option<Ref>),
    SortedNumbers,
    BigTree(Ref),
    NumberArguments,
    NumberConstant,
    NumberMethod(Ref, Ref),
    Borrow,
    File,
    BorrowedFile,
    Bytes,
    ResultBytes,
    ByteView,
    Table,
    FormatBuffer, FormattedText,
    TitleBuffer,
    LabelBuffer,
    AsciiText,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Results {
    WorkerValue, PoolTask(Ref), FreshMap,
    Tuple { count: usize, text: u64 },
    None,
    Values { count: usize, named: bool },
    BytesAndError,
    StaticPointer,
    OwnedString, BufferText, FreshSlice, Number, InspectNumber,
}

struct Check<'a, 's> {
    cleanup:Option<cleanup::Audit>,
    coverage: &'a mut Coverage,
    r: &'a Resolver<'s>,
    procedures: &'a HashMap<Ref, Ref>,
    proofs: Option<&'a crate::fnsafety::Proofs>,
    shapes: values::Shapes<'a, 's>,
    zero_records: HashMap<Ref,bool>,
    read_plans: HashMap<Ref,Option<Vec<Ref>>>,
    record_fields: HashMap<Ref,HashMap<String,(Ref,Ref)>>,
    read_only_records: HashMap<Ref,bool>,
    atoms: HashMap<Ref,Option<Local>>,
    sizes: HashMap<Ref,bool>,
    locals: HashMap<String, Local>,
    declared: Vec<String>,
    deferred: HashSet<String>,
    has_sets: bool,
    has_nested_arrays: bool,
    views: return_views::Views,
    entry: Ref,
    raylib: bool,
    math: bool,
    thread: bool,
    clock_or_rand: bool,
    window: Window,
    fps_on_exit: bool,
    gap: Option<Event>,
    calls: Vec<Ref>,
    helpers: helpers::Helpers,
    private: private::Summaries,
    flags: Flags,
    fallthrough: bool,
    active_helper: Option<(Ref, Window)>,
    active_types: Option<crate::semantics::Substitutions>,
    returns: Results,
    in_helper: bool,
    promoted: HashSet<Ref>,
    switch_phase: Option<Window>,
    loop_phases: Vec<(Ref, Window)>,
    using_ray: bool,
    pending_resets: usize,
    buffer_candidates: labels::Candidates,
    uses_runtime: bool,
    numbers: bool,
    registry: Option<format::Registry>,
    number_cleanups: HashSet<Ref>,
    cleanup_runs: HashMap<Ref,(usize,usize)>,
    numeric_formats: HashSet<Ref>,
    numeric_collections: Vec<numeric_collections::Collection>,
    collection_results: Vec<(Ref,Ref)>,
}
impl Check<'_, '_> {
    fn note(&mut self, at: Ref, reason: impl Into<String>) {
        if self.gap.is_none() {
            let detailed = !self.calls.is_empty();
            self.gap = Some(match self.shapes.exhausted {
                Some((site, limit)) => Event::limit(self.r, site, limit, &self.calls, detailed),
                None => Event::at(self.r, at, reason).with_context(self.r,
                    self.r.sources[at.file].text(at.node), &self.calls, detailed),
            });
        }
    }
    fn step(&mut self, at: Ref, depth: usize) -> bool {
        self.shapes.step(at, depth)
    }
    fn local(&self, at: Ref, kind: Local) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Ident"
            && match self.locals.get(s.text(at.node)) {
                Some(Local::LiteralBool(..)) => kind == Local::Scalar,
                Some(Local::WritableTable) if kind == Local::Table => true,
                local => local == Some(&kind),
            }
    }

    // Literal parameter facts are readable but cannot authorize a mutable
    // place or an address. Match the declaration as well as its spelling.
    fn literal_parameter(&self, at: Ref) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let Local::LiteralBool(name, value) = *self.locals.get(s.text(at.node))? else {
            return None;
        };
        let sym = &self.r.symbols[self.r.symbol(at)?];
        (sym.parameter && sym.reference.file == at.file && sym.name_node == name).then_some(value)
    }

    // A literal-initialized package bool has process-lifetime scalar storage.
    // Guards and direct writes can refine its value along a path,
    // while leaving pointer-taking and reference-bearing globals to other proofs.
    fn flag_decl(&self, at: Ref) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Ident" {
            return None;
        }
        let id = self.r.symbol(at)?;
        let sym = &self.r.symbols[id];
        let decl = sym.reference;
        let src = &self.r.sources[decl.file];
        (src.node(sym.scope).kind == "File"
            && src.node(decl.node).mutable
            && !sym.immutable
            && sym.projection.is_none()
            && src.group(decl.node, "attributes").is_empty()
            && src.group(decl.node, "names").len() == 1
            && sym
                .annotation
                .is_none_or(|node| self.r.native_builtin(Ref { node, ..decl }, "bool"))
            && sym.value.is_some_and(|node| {
                let init = Ref { node, ..decl };
                self.r.native_builtin(init, "true") || self.r.native_builtin(init, "false")
            }))
        .then_some(decl)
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
            self.deferred.remove(&name);
        }
    }
    fn scoped_stmt(&mut self, at: Ref, depth: usize) -> bool {
        let mark = self.declared.len();
        let phase = self.window;
        let verified = self.stmt(at, depth) && self.window == phase && self.pending_resets == 0;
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
    // Split results own the header array only. Each word borrows bytes.
    // Restrict the source to storage lasting at least through this scope.
    // A dynamically owned source must already have its cleanup registered.
    fn split_source(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if self.static_text(at, depth) { return true; }
        if self.local(at, Local::OwnedText) { return self.deferred.contains(s.text(at.node)); }
        if self.argument_text(at, depth + 1) { return true; }
        if !self.local(at, Local::Text) { return false; }
        let Some(id) = self.r.symbol(at) else { return false; };
        let sym = &self.r.symbols[id];
        !sym.parameter && sym.value.is_some_and(|node| {
            let source = Ref {node, ..sym.reference};
            self.static_text(source, depth + 1) || self.argument_text(source, depth + 1)
        })
    }
    fn split_text_parts(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Call" { return false; }
        let Some(callee) = s.role(at.node, "callee") else { return false };
        let spelling = s.text(callee).rsplit('.').next().unwrap_or("");
        if crate::memory_contracts::split_text_arity("core:strings", spelling).is_none() { return false; }
        let Some(member) = self.r.library_member(Ref {node:callee, ..at}, "core:strings") else { return false };
        let args = s.group(at.node, "args");
        crate::memory_contracts::split_text_arity("core:strings", &member) == Some(args.len())
            && self.split_source(Ref {node:args[0], ..at}, depth + 1)
            && args.get(1).is_none_or(|n| self.static_text(Ref {node:*n, ..at}, depth + 1))
            && args.get(2).is_none_or(|n| self.expr(Ref {node:*n, ..at}, depth + 1))
    }

    // Branches yielding static data can be joined without transferring a
    // borrow from a runtime owner. Each condition must itself be checked.
    fn literal_choice(&mut self, at:Ref, depth:usize)->bool {
        let s=&self.r.sources[at.file];
        let child=|node|Ref{node,..at};
        self.step(at,depth) && match s.node(at.node).kind.as_str() {
            "Literal"=>s.node(at.node).op=="string",
            "Ternary"=>s.role(at.node,"cond").is_some_and(|v|self.assertion_operand(child(v),depth+1))
                && ["x","y"].iter().all(|key|s.role(at.node,key).is_some_and(|v|self.literal_choice(child(v),depth+1))),
            _=>false,
        }
    }
    fn text_value(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        self.argument_text(at, depth + 1) || self.row_text(at,depth+1) || (s.node(at.node).kind == "Index"
            && s.role(at.node, "expr").is_some_and(|node| {
                let base = Ref { node, ..at };
                s.node(node).kind == "Ident"
                    && (self.local(base, Local::TextParts) || self.local(base, Local::StaticWords)
                        || self.local(base, Local::LiteralTexts) || self.r.symbol(base).is_some_and(|id| {
                        let sym = &self.r.symbols[id];
                        (sym.constant || sym.immutable)
                            && !sym.parameter
                            && sym
                                .value
                                .is_some_and(|node| self.shapes.text_table(Ref { node, ..sym.reference }))
                    }))
            })
            && s.role(at.node, "index")
                .is_some_and(|node| self.expr(Ref { node, ..at }, depth + 1)))
            || s.node(at.node).kind == "Ternary" && self.literal_choice(at, depth + 1)
            || self.local(at, Local::AsciiText)
            || self.local(at, Local::Text)
            || self.local(at, Local::OwnedText)
            || (matches!(s.node(at.node).kind.as_str(), "Binary" | "Paren")
                || s.node(at.node).kind == "Ident" && !self.locals.contains_key(s.text(at.node)))
                && self.shapes.constant_text(at, depth + 1)
            || s.node(at.node).kind == "Slice"
                && s.role(at.node, "expr")
                    .is_some_and(|node| self.local(Ref { node, ..at }, Local::OwnedText) || self.local(Ref{node,..at},Local::Text))
                && ["low", "high"].iter().all(|key| {
                    s.role(at.node, key)
                        .is_none_or(|node| self.expr(Ref { node, ..at }, depth + 1))
                })
            || s.node(at.node).kind == "Literal" && s.node(at.node).op == "string"
            || s.node(at.node).kind == "Call"
                && s.role(at.node, "callee")
                    .is_some_and(|node| self.r.native_builtin(Ref { node, ..at }, "string"))
                && matches!(s.group(at.node,"args"),[node] if self.buffer_view(Ref{node:*node,..at},depth+1) || self.bytes(Ref{node:*node,..at}))
    }
    fn plain_maybe(&self, at:Ref)->bool {
        self.local(at,Local::Scalar) && self.r.symbol(at).is_some_and(|i|{
            let sym=&self.r.symbols[i];let s=&self.r.sources[sym.reference.file];
            sym.annotation.is_some_and(|n|s.node(n).kind=="Call" && s.role(n,"callee").is_some_and(|node|self.r.native_builtin(Ref{node,..sym.reference},"Maybe")))
        })
    }
    fn defer_owner(&mut self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        let Some(stmt) = s.role(at.node, "stmt") else {
            return false;
        };
        let Some(call) = s.role(stmt, "expr") else {
            return false;
        };
        if s.node(call).kind != "Call"
            || !s
                .role(call, "callee")
                .is_some_and(|node| self.r.native_builtin(Ref { node, ..at }, "delete"))
        {
            return false;
        }
        let [arg] = s.group(call, "args") else {
            return false;
        };
        let owner = Ref { node: *arg, ..at };
        if self.batch_record(owner).is_none() && self.map_rows(owner).is_none() && !self.collection_owner(owner) && !self.local(owner,Local::TextKeyMap) && !self.local(owner,Local::ClosedSlice)
            && self.record_queue(owner).is_none() && !matches!(self.row_kind(owner),Some(Local::OwnedRows(_))) && ![Local::Big, Local::OwnedText, Local::Bytes, Local::TextParts, Local::PointerQueue, Local::SliceOwner].iter().any(|k| self.local(owner, *k)) {
            return false;
        }
        let Some(index) = self.r.lookup(Ref { node: *arg, ..at }, s.text(*arg)) else {
            return false;
        };
        let sym = &self.r.symbols[index];
        let ok = sym.reference.file == at.file
            && s.node(sym.reference.node).parent == s.node(at.node).parent
            && self.deferred.insert(s.text(*arg).to_owned());
        if ok && self.local(owner,Local::Big) {self.record_number_cleanup(owner,at);}
        if ok && !self.coverage.unreleased_maps.is_empty() && self.local(owner, Local::PlainMap) {
            let decl = sym.reference;
            if let [node] = s.group(decl.node, "values") {
                let site = Ref { node: *node, ..decl };
                if self.coverage.unreleased_maps.contains(&site) && self.reaches_number_cleanup(decl, at) {
                    self.coverage.unreleased_maps.remove(&site);
                }
            }
        }
        ok
    }

    fn interpolation(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Interpolation" {
            return false;
        }
        self.uses_runtime = true;
        s.node(at.node).data["manual_lifetime"] != true && self.interpolation_fields(at, depth)
    }
    fn interpolation_fields(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Interpolation"
            && s.group(at.node, "args").iter().all(|node| {
                let arg = Ref {node:*node,..at};
                self.consumed_text(arg,depth+1) || self.expr(arg,depth+1) || self.big_operand(arg,depth+1)
            })
    }

    // Only in a consuming position. A conditional may select a
    // temporary or a live borrow. This does not turn either into an owner.
    fn consumed_text(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        match s.node(at.node).kind.as_str() {
            "Interpolation" => self.step(at,depth) && self.interpolation(at,depth+1),
            "SwitchExpr" => matches!(self.result_slots(at, 1, false, depth + 1).as_deref(),
                Some([results::Slot::Text])),
            "Paren" => self.step(at,depth) && s.role(at.node,"expr")
                .is_some_and(|node| self.consumed_text(Ref{node,..at},depth+1)),
            "Ternary" | "WhenExpr" => self.step(at,depth)
                && s.role(at.node,"cond").is_some_and(|node|self.expr(Ref{node,..at},depth+1))
                && ["x","y"].iter().all(|key|s.role(at.node,key)
                    .is_some_and(|node|self.consumed_text(Ref{node,..at},depth+1))),
            _ => self.local(at, Local::TextView) || self.text_value(at,depth),
        }
    }

    fn bind_range(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let names = s.group(at.node, "names");
        let Some(range) = s.role(at.node, "expr") else {
            return false;
        };
        if !matches!(s.node(at.node).op.as_str(),""|"reverse") || s.role(at.node, "init").is_some() {
            return false;
        }
        if ["index_type", "value_type"].iter().any(|k| {
            s.role(at.node, k)
                .is_some_and(|n| !values::number(self.r, Ref { node: n, ..at }))
        }) {
            return false;
        }
        let range_at = Ref { node: range, ..at };
        if self.map_rows(range_at).is_some() || self.joined_range(range_at) {
            // A copied header borrows its table and cannot grow or free it.
            return matches!(names, [v] if s.node(*v).kind=="Ident" && self.bind(s.text(*v),Local::MapInput));
        }
        if self.local(range_at, Local::MapInput) || self.local(range_at, Local::PlainMap) {
            return (1..=2).contains(&names.len()) && names.iter().all(|&v|
                s.node(v).kind=="Ident" && (s.text(v)=="_" || self.bind(s.text(v),Local::Scalar)));
        }
        // Header and text bytes stay live. Neither binding may be a
        // reference to a mutable string slot.
        if self.local(range_at, Local::TextParts) || self.argument_list(range_at)
            || self.literal_strings(range_at, depth + 1) {
            let [first, rest @ ..] = names else { return false };
            return s.node(*first).kind == "Ident"
                && (s.text(*first) == "_" || self.bind(s.text(*first), Local::Text))
                && (rest.is_empty() || matches!(rest, [idx] if s.node(*idx).kind=="Ident"
                    && (s.text(*idx)=="_" || self.bind(s.text(*idx),Local::Scalar))));
        }
        if self.local(range_at, Local::NumberArguments) {
            return matches!(s.group(at.node,"bindings"),[v] if s.node(*v).kind=="Ident"
                && self.bind(s.text(*v),Local::BorrowedLogical));
        }
        if self.has_sets {
            if let Some(kind) = self.set_element(range_at,depth+1) {
                return matches!(names, [name] if s.node(*name).kind=="Ident" && self.bind(s.text(*name),kind));
            }
        }
        if self.has_nested_arrays {
            if let Some(kind)=self.nested_range(range_at,depth+1) {
                let [value, rest @ ..]=names else{return false};
                return s.node(*value).kind=="Ident" && self.bind(s.text(*value),kind)
                    && (rest.is_empty() || matches!(rest,[idx] if s.node(*idx).kind=="Ident" && self.bind(s.text(*idx),Local::Scalar)));
            }
        }
        if s.node(at.node).op=="reverse" {return false}
        let queue = self.local(range_at, Local::PointerQueue);
        let text = self.local(range_at, Local::OwnedText) || self.local(range_at, Local::Text);
        let table = s.node(range).kind=="Paren" && s.role(range,"expr").is_some_and(|node|self.shapes.table(Ref{node,..at},depth+1))
            || self.view(range_at, false) || self.local(range_at, Local::Table) || self.shapes.table(range_at, depth + 1);
        let inline_slice = s.node(range).kind == "Slice"
            && s.role(range, "expr").is_some_and(|v| {
                self.shapes.literal(Ref { node: v, ..at }, depth + 1)
                    && self
                        .shapes
                        .resolved_inline(Ref { node: v, ..at }, None, depth + 1)
            })
            && ["low", "high"].iter().all(|k| {
                s.role(range, k)
                    .is_none_or(|v| self.expr(Ref { node: v, ..at }, depth + 1))
            });
        let record_queue = self.record_queue(range_at).filter(|(_, unfilled)| !*unfilled);
        let record_element = if !self.zero_records.is_empty() {
            self.record_part(range_at, depth + 1)
                .and_then(|ty| self.record_definition(ty, depth + 1))
                .and_then(|ty| {
                    let src = &self.r.sources[ty.file];
                    (src.node(ty.node).kind == "ArrayType" && src.role(ty.node, "len").is_some())
                        .then(|| src.role(ty.node, "elem").map(|node| Ref { node, ..ty }))
                        .flatten()
                })
        } else {
            None
        };
        if record_queue.is_some()
            || self.batch_record(range_at).is_some() && names.first().is_some_and(|n|s.node(*n).kind=="Ident")
            || record_element.is_some()
            || table
            || queue
            || text
            || inline_slice
            || [
                Local::Array,
                Local::Buffer,
                Local::Borrow,
                Local::Scalar,
                Local::ArrayOwner,
                Local::InlineZip,
                Local::SliceOwner,
                Local::ArenaSlice,
            ]
            .iter()
            .any(|k| self.local(range_at, *k))
            || matches!(s.node(range).kind.as_str(), "Compound" | "Selector" | "Index")
                && self.expr(range_at, depth + 1)
        {
            let [value, rest @ ..] = names else {
                return false;
            };
            let name = if s.node(*value).kind == "Unary" && s.node(*value).op == "&" {
                if record_queue.is_some()
                    || table
                    || queue
                    || text
                    || inline_slice
                    || self.local(range_at, Local::InlineZip)
                {
                    return false;
                }
                s.role(*value, "expr").unwrap_or(*value)
            } else {
                *value
            };
            let kind = if let Some((ty, _)) = record_queue {
                Local::RootPointer(ty)
            } else if let Some(ty) = record_element {
                if s.node(*value).kind == "Unary" {
                    Local::RecordView(ty)
                } else {
                    Local::Record(ty)
                }
            } else if queue {
                let Some(scope) = self.declaration_block(range_at) else {
                    return false;
                };
                Local::Element(scope)
            } else {
                Local::Scalar
            };
            return s.node(name).kind == "Ident"
                && (s.text(name) == "_" || self.bind(s.text(name), kind))
                && match rest {
                    [] => true,
                    [i] => s.node(*i).kind == "Ident" && self.bind(s.text(*i), Local::Scalar),
                    _ => false,
                };
        }
        matches!(names, [v] if s.node(*v).kind == "Ident")
            && s.node(range).kind == "Binary"
            && matches!(s.node(range).op.as_str(), "..<" | "..=")
            && ["left", "right"].iter().all(|k| {
                s.role(range, k)
                    .is_some_and(|node| self.expr(Ref { node, ..at }, depth + 1))
            })
            && self.bind(s.text(names[0]), Local::Scalar)
    }

    fn branch_phase(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        let text = s.text(at.node);
        let is_break = text.ends_with("or_break");
        (is_break || text.ends_with("or_continue"))
            && s.ancestors(at.node)
                .find(|n| {
                    matches!(s.node(*n).kind.as_str(), "For" | "Range" | "Procedure")
                        || is_break && matches!(s.node(*n).kind.as_str(), "Switch" | "TypeSwitch")
                })
                .is_some_and(|n| {
                    if matches!(s.node(n).kind.as_str(), "Switch" | "TypeSwitch") {
                        self.switch_phase == Some(self.window)
                    } else {
                        self.loop_phases.contains(&(Ref { node: n, ..at }, self.window))
                    }
                })
    }

    // Odin has already checked the arity and the destination types. Unpacking
    // additionally needs a live operand and an inline-storage proof for every
    // component, including discarded fields. Never evaluate the source per slot.
    fn plain_values(&mut self, at: Ref, nodes: &[NodeId], ordinary_arity: bool, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let mut expanded = false;
        for &node in nodes {
            let value = Ref { node, ..at };
            let mut inner = node;
            while s.node(inner).kind == "Paren" {
                if !self.step(Ref { node: inner, ..at }, depth) {
                    return false;
                }
                let Some(next) = s.role(inner, "expr") else {
                    return false;
                };
                inner = next;
            }
            let Some(operand) = self.r.value_expansion_operand(Ref { node: inner, ..at }) else {
                if !self.required_expr(value, depth) {
                    return false;
                }
                continue;
            };
            expanded = true;
            if !self.required_expr(operand, depth + 1) {
                return false;
            }
            if !self.shapes.resolved_inline(operand, None, depth) {
                self.note(
                    operand,
                    "Vet needs an inline-storage proof for every component of this expanded value.",
                );
                return false;
            }
        }
        ordinary_arity || expanded
    }

    // A fixed child can be inspected with its parent. Never use this for
    // lists (arguments, elements, statements), which each need a work charge.
    fn immediate(&self, at: Ref, depth: usize) -> bool {
        let n = self.r.sources[at.file].node(at.node);
        depth <= values::NESTING_LIMIT && n.kind == "Literal"
            && matches!(n.op.as_str(), "integer" | "float" | "rune")
    }
    // Use only where the expression must pass. Some callers first try a
    // plain expression and then accept a table, borrowed text or owner.
    fn required_expr(&mut self, at: Ref, depth: usize) -> bool {
        if self.expr(at, depth) {
            return true;
        }
        let reason = match self.r.sources[at.file].node(at.node).kind.as_str() {
            "Ident" => "Vet cannot establish the value and backing storage of this name.",
            "Unary" => "Vet needs the lifetime and permitted uses of this operand.",
            "Slice" | "Index" => "Vet needs a live backing allocation and checked bounds for this access.",
            _ => "Vet cannot establish this operand's value and effects on storage.",
        };
        self.note(at, reason);
        false
    }

    fn expr(&mut self, at: Ref, depth: usize) -> bool {
        let result = self.expr_proof(at, depth);
        if result { self.coverage.checked(at); }
        result
    }
    fn expr_proof(&mut self, at: Ref, depth: usize) -> bool {
        // Cache simple, effect-free reads. Local bindings still need to be
        // live in this invocation. The source and resolver are fixed for package constants.
        if let Some(expected) = self.atoms.get(&at) {
            if expected.is_none_or(|kind|self.local(at,kind)) { return true; }
        }
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |key| s.role(at.node, key).map(|node| Ref { node, ..at });
        if self.has_sets && self.set_test(at, depth) { return true; }
        match n.kind.as_str() {
            "Literal" if matches!(n.op.as_str(), "integer" | "float" | "rune") => {
                self.atoms.insert(at,None);
                true
            }
            "Ident" => {
                if let Some(kind) = [Local::Scalar,Local::StaticValue,Local::Array].into_iter().find(|k|self.local(at,*k)) {
                    self.atoms.insert(at,Some(kind));
                    true
                } else if self.shapes.literal(at, depth) || self.flag_decl(at).is_some() {
                    self.atoms.insert(at,None);
                    true
                } else {
                    self.raylib && self.color(at) || self.promoted_field(at)
                }
            }
            "OrElse" if child("x").is_some_and(|x| s.node(x.node).kind == "Call"
                && s.node(x.node).spans.contains_key("ellipsis") && self.reduction(x, depth + 1, false)) =>
                child("y").is_some_and(|y| self.required_expr(y, depth + 1)),
            "OrPanic" if s.thor => child("expr").is_some_and(|v|self.text_map_slot(v,depth+1)
                || s.node(v.node).kind=="Call" && s.node(v.node).spans.contains_key("ellipsis")
                    && self.reduction(v,depth+1,false)
                || self.tuple_call(v,true,depth+1)==Some((1,0))),
            "Runtime" if s.thor => child("expr").is_some_and(|v| self.required_expr(v, depth + 1)),
            "Paren" | "Unary" if n.kind == "Paren" || matches!(n.op.as_str(), "+" | "-" | "!" | "~") => {
                child("expr").is_some_and(|v| self.immediate(v,depth+1) || self.expr(v, depth + 1))
            }
            "TypeAssertion" => {
                child("type").is_some_and(|v| self.shapes.plain(v, depth + 1))
                    && child("expr").is_some_and(|v| self.expr(v, depth + 1))
            }
            "OrBranch" => {
                child("expr").is_some_and(|v| self.map_read(v,false,depth+1) || s.node(v.node).kind == "TypeAssertion" && self.expr(v, depth + 1))
                    && self.branch_phase(at)
            }
            "Ternary" => ["cond", "x", "y"]
                .iter()
                .all(|key| child(key).is_some_and(|v| self.required_expr(v, depth + 1))),
            // The frontend stores every selector, match and result as a synthetic call argument.
            "SwitchExpr" | "SwitchResults" => {
                !s.group(at.node, "args").is_empty()
                    && s.group(at.node, "args")
                        .iter()
                        .all(|node| self.expr(Ref { node: *node, ..at }, depth + 1))
            }
            "SwitchBreak" => true,
            "CaseComparison" => child("expr").is_some_and(|v| self.expr(v, depth + 1)),
            "ImplicitSelector" => true,
            "Deref" => child("expr").is_some_and(|c| {
                    let Some(proc)=self.called_body(c,depth+1) else {return false;};
                    self.static_result(proc,depth+1) && self.helper(proc,s.group(c.node,"args"),c,depth+1)
                }) || self.place(at, depth + 1)
                || child("expr").is_some_and(|p| self.element_region(p, depth + 1).is_some()),
            "Selector" => {
                if child("expr").is_some_and(|base| self.local(base, Local::CallerLocation))
                    && child("field").is_some_and(|f| matches!(s.text(f.node), "line" | "column")) {
                    return true;
                }
                if self.borrowed_field(at, false, depth + 1) { return true; }
                if self.raylib && self.ray_dimension(at) {return true}
                self.has_nested_arrays && self.nested_read(at,depth+1) || self.plain_record_part(at,depth+1) || child("expr").is_some_and(|v| self.local(v, Local::Borrow))
                    || self.shapes.literal(at, depth)
                    || child("expr").is_some_and(|v| self.expr(v, depth + 1))
            }
            "Index" => {
                if self.map_read(at, false, depth + 1) { return true; }
                if self.raylib && self.pixel_index(at,depth+1){return true}
                if self.has_nested_arrays && self.nested_read(at,depth+1) {return true}
                if let (Some(base),Some(idx))=(child("expr"),child("index")) {
                    if s.node(base.node).kind=="Call" && self.temporary_view_read(base,Some(idx),depth+1) {return true;}
                }
                child("expr").is_some_and(|v| {
                    self.expr(v, depth + 1)
                        || self.local(v, Local::Borrow)
                        || self.local(v, Local::Table) || self.view(v, false)
                        || self.local(v, Local::ArrayOwner)
                        || self.local(v, Local::Buffer)
                        || self.local(v, Local::ByteView)
                        || self.bytes(v)
                        || self.local(v, Local::InlineZip)
                        || self.materialized_field(v, true, depth + 1)
                        || self.borrowed_field(v, true, depth + 1)
                        || self.local(v, Local::SliceOwner)
                        || self.local(v, Local::ArenaSlice)
                        || self.shapes.table(v, depth + 1)
                }) && child("index").is_some_and(|v| self.immediate(v,depth+1) || self.expr(v, depth + 1))
            }
            "Compound" => {
                child("type").is_none_or(|v| self.shapes.plain(v, depth + 1))
                    && s.group(at.node, "elems").iter().all(|v| {
                        let elem = if s.node(*v).kind == "FieldValue" {
                            if !s
                                .role(*v, "field")
                                .is_some_and(|f| matches!(s.node(f).kind.as_str(), "Ident" | "ImplicitSelector"))
                            {
                                return false;
                            }
                            s.role(*v, "value")
                        } else {
                            Some(*v)
                        };
                        elem.is_some_and(|node| self.expr(Ref { node, ..at }, depth + 1))
                    })
            }
            "Binary" if n.op=="++" && s.thor => self.shapes.concat(at,false,depth+1),
            "Binary" if matches!(n.op.as_str(), "==" | "!=") &&
                child("left").is_some_and(|v|self.context_allocator(v))
                && child("right").is_some_and(|v|self.local(v,Local::AllocatorSnapshot)) => true,
            "Binary" if matches!(n.op.as_str(), "==" | "!=")
                && self.collection_comparison(at, depth + 1) => true,
            "Binary" if matches!(n.op.as_str(), "in" | "not_in")
                && child("right").is_some_and(|v| self.local(v, Local::PlainSet)) =>
                    child("left").is_some_and(|v| self.assertion_operand(v, depth + 1)),
            "Binary" if matches!(n.op.as_str(), "==" | "!=")
                && child("left").is_some_and(|v| self.local(v,Local::Text) || self.local(v,Local::OwnedText))
                && child("right").is_some_and(|v| self.static_text(v,depth+1) || self.local(v,Local::Text) || self.local(v,Local::OwnedText)) => true,
            "Binary" if matches!(n.op.as_str(),"=="|"!=") && child("right").is_some_and(|v|s.node(v.node).kind=="ImplicitSelector")
                && child("left").is_some_and(|v|self.local(v,Local::Scalar)) => true,
            "Binary" if matches!(n.op.as_str(),"=="|"!=") && child("right").is_some_and(|v|self.r.native_builtin(v,"nil"))
                && child("left").is_some_and(|v|self.plain_maybe(v)) => true,
            "Binary" if matches!(n.op.as_str(),"=="|"!=") && child("right").is_some_and(|v|self.r.native_builtin(v,"nil")) && child("left").is_some_and(|v|self.link_type(v,depth+1).is_some()) => true,
            "Binary"
                if matches!(n.op.as_str(), "==" | "!=")
                    && child("left")
                        .is_some_and(|v| self.local(v, Local::ReadError) || self.resize_status(v, depth + 1)) =>
            {
                child("right").is_some_and(|v| self.r.native_builtin(v, "nil"))
            }
            "Binary" => {
                matches!(
                    n.op.as_str(),
                    "+" | "-"
                        | "*"
                        | "**"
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
                        | "..<"
                        | "..="
                        | "in"
                        | "not_in"
                        | "<<"
                        | ">>"
                ) && ["left", "right"]
                    .into_iter()
                    .all(|k| child(k).is_some_and(|v| self.immediate(v,depth+1) || self.required_expr(v, depth + 1)))
            }
            "Call" => {
                let Some(callee) = child("callee") else {
                    return false;
                };
                let args = s.group(at.node, "args");
                if self.inline_operation(at,callee,args,depth+1){return true;}
                // Odin already checked this type operand. A layout query
                // reads no value, even if its spelling contains a call.
                if matches!(args, [_]) && ["size_of","align_of"].iter()
                    .any(|k| self.r.native_builtin(callee,k)) { return true; }
                if ["min","max"].iter().any(|k|self.r.native_builtin(callee,k))
                    && matches!(args,[ty] if values::number(self.r,Ref{node:*ty,..at})) { return true; }
                if matches!(s.text(callee.node).rsplit('.').next(), Some("min" | "max"))
                    && self.reduction(at, depth + 1, false) { return true; }
                if matches!(s.text(callee.node).rsplit('.').next(),Some("and" | "or"))
                    && matches!(crate::evaluation::library_member(self.r,callee,"thor:basic").as_deref(), Some("and" | "or")) {
                    return args.iter().all(|n| {
                        let arg=Ref{node:*n,..at};
                        self.expr(arg,depth+1) || self.live_flat_slice(arg,depth+1)
                            || s.node(*n).kind=="Slice" && s.role(*n,"expr").is_some_and(|v|self.local(Ref{node:v,..at},Local::Scalar)
                                && self.shapes.resolved_inline(Ref{node:v,..at},None,depth+1))
                            && ["low","high"].iter().all(|k|s.role(*n,k).is_none_or(|v|self.expr(Ref{node:v,..at},depth+1)))
                    });
                }
                // Builtin copy moves only the common prefix and permits overlap.
                // Restrict it to flat storage so it cannot install a new alias.
                if s.text(callee.node).ends_with("sort_by")
                    && self.r.library_member(callee,"core:slice").as_deref()==Some("sort_by") {
                    return matches!(args,[v,f] if self.copy_destination(Ref{node:*v,..at},depth+1)
                        && self.comparator(Ref{node:*f,..at},None,depth+1));
                }
                if self.r.native_builtin(callee,"copy") {
                    return matches!(args, [dst, src] if self.copy_destination(Ref{node:*dst,..at}, depth+1)
                        && self.live_flat_slice(Ref{node:*src,..at}, depth+1));
                }
                if self.r.native_builtin(callee, "cap")
                    && matches!(args,[v] if self.local(Ref{node:*v,..at},Local::Array)) {
                    return true;
                }
                if self.r.native_builtin(callee, "len")
                    && matches!(args,[v] if self.local(Ref{node:*v,..at},Local::TextParts)
                        || self.collection_owner(Ref{node:*v,..at})
                        || self.live_text_list(Ref{node:*v,..at})
                        || self.live_flat_slice(Ref{node:*v,..at},depth+1)) {return true;}
                if args.is_empty() && s.text(callee.node).rsplit('.').next()==Some("get_processor_core_count") && self.r.library_member(callee,"core:os").as_deref()==Some("get_processor_core_count"){return true}
                if self.basic_scalar(at,callee,depth+1,false) || self.library_read(at, callee, depth + 1) { return true; }
                if self.local_buffer_call(at,callee,depth+1){return true}
                if self.r.native_builtin(callee, "clamp")
                    && args.len() == 3
                    && args.iter().all(|n| self.expr(Ref { node: *n, ..at }, depth + 1))
                {
                    return true;
                }
                if self.clock_or_rand
                    && self.r.library_member(callee, "core:math/rand").as_deref() == Some("choice")
                    && matches!(args,[v] if (self.shapes.table(Ref{node:*v,..at},depth+1) || s.node(*v).kind=="Slice" && ["low","high"].iter().all(|k|s.role(*v,k).is_none())
                            && s.role(*v,"expr").is_some_and(|n|self.place(Ref{node:n,..at},depth+1))))
                {
                    return true;
                }
                if matches!(s.text(callee.node), "len" | "clear" | "append")
                    && self.r.native_builtin(callee, s.text(callee.node))
                {
                    if matches!(args,[v] if s.text(callee.node)=="len" && (self.fixed_storage(Ref{node:*v,..at},depth+1).is_some() || self.view(Ref{node:*v,..at},false) || self.place(Ref{node:*v,..at},depth+1) || s.node(*v).kind=="Call" && self.temporary_view_read(Ref{node:*v,..at},None,depth+1))) {
                        return true;
                    }
                    if let [ptr, rest @ ..] = args {
                        if matches!(s.text(callee.node), "clear" | "append")
                            && s.node(*ptr).kind == "Unary"
                            && s.node(*ptr).op == "&"
                            && s.role(*ptr, "expr")
                                .is_some_and(|n| self.place(Ref { node: n, ..at }, depth + 1))
                            && (s.text(callee.node) == "clear" && rest.is_empty()
                                || s.text(callee.node) == "append"
                                    && (rest.len() == 1 && self.expr(Ref { node: rest[0], ..at }, depth + 1)
                                        || rest.len()>1 && !n.spans.contains_key("ellipsis")
                                            && rest.iter().all(|&node|self.assertion_operand(Ref{node,..at},depth+1))))
                        {
                            return true;
                        }
                    }
                }
                if self.has_nested_arrays {
                    if let Some(ok)=self.transfer_call(at,depth+1){return ok}
                    if let Some(ok)=self.nested_op(at,callee,depth+1) {return ok}
                }
                if let Some(ok) = self.array_op(at, callee, depth) {
                    return ok;
                }
                if s.text(callee.node).rsplit('.').next() == Some("parse_int")
                    && self.r.library_member(callee, "core:strconv").as_deref() == Some("parse_int")
                    && matches!(args, [text] if self.text_value(Ref {node:*text, ..at}, depth + 1)) {
                    return true;
                }
                if self.io_call(at, callee, depth) {
                    return true;
                }
                if self.raylib {
                    if let Some(ok) = self.ray_call(at, callee, depth, false) {
                        return ok;
                    }
                }
                if self.r.native_builtin(callee, "len")
                    && matches!(args,[v] if self.interpolation(Ref {node:*v,..at},depth+1) || self.text_value(Ref {node:*v,..at},depth+1))
                {
                    return true;
                }
                let valid = if let Some(p) = self.called_body(at,depth+1) {
                    if self.r.sources[p.file].node(p.node).data["pure"] != true {
                        let checked = self.byte_result_names(p).is_none() && !self.static_result(p,depth+1) && !self.string_result(p) && self.helper(p, args, at, depth + 1);
                        if !checked && self.gap.is_none() {
                            self.note(at, format!("The arguments or signature of '{}' lack a verified plain-value or local-borrow contract.",s.text(callee.node)));
                        }
                        return checked;
                    }
                    return self.checked_fn_call(p, at, depth, false).is_some();
                } else if self.local(callee, Local::NumericType) || self.shapes.plain(callee, depth + 1) {
                    args.len() == 1
                } else if matches!(s.text(callee.node), "min" | "max" | "abs")
                    && self.r.native_builtin(callee, s.text(callee.node))
                {
                    if s.text(callee.node) == "abs" {
                        args.len() == 1
                    } else {
                        args.len() >= 2
                    }
                } else if self.clock_or_rand
                    && self
                        .shapes
                        .clock_or_rand(callee, depth + 1)
                        .is_some_and(|func| func.arity() == args.len())
                {
                    true
                } else if self.math {
                    self.shapes.math_arity(callee, depth + 1) == Some(args.len())
                } else {
                    false
                };
                if !valid {
                    self.note(at, missing_call_effects(self.r, callee));
                    return false;
                }
                args.iter()
                    .all(|node| self.required_expr(Ref { node: *node, ..at }, depth + 1))
            }
            _ => false,
        }
    }
    // String helpers in elidable assertions must be effect-free. Only
    // accept direct expression bodies over literal text and by-value scalar
    // parameters. In particular no defaults, nested calls or captured reads.
    fn text_comparison_arg(&mut self, at: Ref, depth: usize) -> bool {
        if self.immediate(at, depth) {return false;}
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "Ident" && self.locals.contains_key(s.text(at.node)) {
            return self.local(at,Local::Text) || self.local(at,Local::OwnedText) || self.local(at,Local::TextView);
        }
        if s.node(at.node).kind=="Slice" && s.role(at.node,"expr").is_some_and(|v|s.node(v).kind=="Literal" && s.node(v).op=="string") {
            return ["low","high","max"].iter().all(|key|s.role(at.node,key).is_none_or(|node|self.assertion_operand(Ref{node,..at},depth+1)));
        }
        if s.node(at.node).kind=="Selector" && self.owned_string_field(at,depth+1)
            || s.node(at.node).kind=="Index" && self.string_element(at,depth+1) {return true;}
        if s.node(at.node).kind=="Index" && s.role(at.node,"expr").is_some_and(|node|self.local(Ref{node,..at},Local::StaticWords)) {
            return s.role(at.node,"index").is_some_and(|node|self.assertion_operand(Ref{node,..at},depth+1));
        }
        if s.node(at.node).kind=="Ternary" {
            return self.step(at,depth)
                && s.role(at.node,"cond").is_some_and(|node|self.assertion_operand(Ref{node,..at},depth+1))
                && ["x","y"].iter().all(|k|s.role(at.node,k).is_some_and(|node|self.text_comparison_arg(Ref{node,..at},depth+1)));
        }
        if s.node(at.node).kind=="Paren" {
            return self.step(at,depth) && s.role(at.node,"expr").is_some_and(|node|self.text_comparison_arg(Ref{node,..at},depth+1));
        }
        if self.text_list_read(at,depth+1) || self.map_read(at,true,depth+1) || self.row_text(at,depth+1)
            || self.shapes.constant_text(at, depth) {
            return true;
        }
        if s.node(at.node).kind != "Call" {
            return false;
        }
        if s.node(at.node).spans.contains_key("ellipsis") {
            return crate::extremaplan::plan(self.r, at).is_some_and(|p| matches!(p.parts.as_slice(),
                [(crate::extremaplan::Part::Slice, v)] if self.local(Ref {node:*v, ..at}, Local::LiteralTexts)));
        }
        let Some(proc) = self.called_body(at, depth + 1) else {
            return false;
        };
        let src = &self.r.sources[proc.file];
        let Some(sig) = src.role(proc.node, "type") else {
            return false;
        };
        let (Some(params), Some(body)) = (src.role(sig, "params"), src.role(proc.node, "body")) else {
            return false;
        };
        let [ret] = src.node(body).children.as_ref() else {
            return false;
        };
        let [value] = src.group(*ret, "values") else {
            return false;
        };
        if !self.string_result(proc)
            || src.node(*ret).kind != "Return"
            || has_directive(src.text(proc.node), &[])
        {
            return false;
        }
        let mut args = self.r.sources[at.file].group(at.node, "args").iter();
        let mut names = HashSet::new();
        for &field in src.node(params).children.iter() {
            let Some(node) = src.role(field, "type") else {
                return false;
            };
            let ty = Ref { node, ..proc };
            if src.node(field).kind != "Field"
                || src.role(field, "default").is_some()
                || src.node(field).data["variadic"] == true
                || !src.group(field, "attributes").is_empty()
                || src.group(field, "names").is_empty()
            {
                return false;
            }
            for &name in src.group(field, "names") {
                let Some(&node) = args.next() else { return false };
                let arg = Ref { node, ..at };
                if !(self.r.native_builtin(ty, "string") && (self.shapes.constant_text(arg, depth + 1)
                    || self.elidable_text(arg,depth+1))
                    || values::number(self.r, ty) && self.shapes.literal(arg, depth + 1))
                {
                    return false;
                }
                names.insert(src.text(name).trim_start_matches('$'));
            }
        }
        if args.next().is_some() {
            return false;
        }
        let mut pending = vec![(*value, depth + 1)];
        while let Some((node, level)) = pending.pop() {
            if !self.step(Ref { node, ..proc }, level) {
                return false;
            }
            let n = src.node(node);
            match n.kind.as_str() {
                "Ident" if names.contains(src.text(node)) => {}
                "Literal" if matches!(n.op.as_str(), "integer" | "string") => {}
                "Paren" | "Binary" if n.kind == "Paren" || matches!(n.op.as_str(), "+" | "*") => {
                    pending.extend(n.children.iter().map(|&v| (v, level + 1)));
                }
                _ => return false,
            }
        }
        true
    }

    fn fixed_literal(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Compound"
            && s.role(at.node, "type").map_or_else(
                || s.thor && s.text(at.node).starts_with('[') && s.text(at.node).ends_with(']'),
                |ty| s.node(ty).kind == "ArrayType" && s.role(ty, "len").is_some(),
            )
    }

    fn readable_sequence(&self, at: Ref) -> bool {
        self.view(at, false)
            || [Local::Array, Local::SliceOwner, Local::ArrayOwner, Local::Table]
                .into_iter()
                .any(|kind| self.local(at, kind))
    }

    // Match the lowering plan, including the optional boolean of a slice
    // reduction. No element count or branch fact is inferred. Restrict this
    // contract to inline elements. Elidable asserts additionally disallow
    // calls that write to local storage, even if the writes are safe.
    fn reduction(&mut self, at: Ref, depth: usize, elidable: bool) -> bool {
        use crate::extremaplan::{plan, Part};
        let s = &self.r.sources[at.file];
        if !self.step(at, depth) {
            return false;
        }
        let child = |node| Ref { node, ..at };
        let Some(parts) = plan(self.r, at) else {
            return false;
        };
        parts.parts.into_iter().all(|(kind, node)| {
            let arg = child(node);
            if !self.step(arg, depth + 1) {
                return false;
            }
            match kind {
                Part::Scalar if !elidable => self.required_expr(arg, depth + 1),
                Part::Scalar => self.assertion_operand(arg, depth + 1),
                Part::Array => {
                    self.local(arg, Local::Array)
                        || self.fixed_literal(arg) && self.assertion_operand(arg, depth + 1)
                }
                Part::Slice => {
                    self.readable_sequence(arg)
                        || !elidable
                            && s.node(node).kind == "Call"
                            && self.temporary_view_read(arg, None, depth + 1)
                        || self.shapes.table(arg, depth + 1)
                        || s.node(node).kind == "Slice"
                            && s.role(node, "expr")
                                .is_some_and(|v| self.readable_sequence(child(v)))
                            && ["low", "high"].iter().all(|k| {
                                s.role(node, k)
                                    .is_none_or(|v| self.assertion_operand(child(v), depth + 1))
                            })
                }
            }
        })
    }

    // Native asserts may be elided, so only accept predicates made of reads
    // and builtin scalar conversions. Never infer a range from the assertion.
    fn assertion_operand(&mut self, at: Ref, depth: usize) -> bool {
        self.step(at, depth) && self.predicate(at, depth)
    }
    // The assertion statement has already paid for the root predicate.
    // All nested expressions still enter through assertion_operand.
    fn predicate(&mut self, at: Ref, depth: usize) -> bool {
        if depth > values::NESTING_LIMIT { return false; }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |node| Ref { node, ..at };
        if self.has_sets && self.set_test(at, depth) { self.coverage.checked(at); return true; }
        if n.kind=="ImplicitSelector" {return true;}
        // Comparing addresses of live strings does not expose either address
        // to another expression. Do not admit raw_data as a scalar.
        if n.kind=="Binary" && matches!(n.op.as_str(),"=="|"!=")
            && ["left","right"].iter().all(|key| s.role(at.node,key).is_some_and(|v| {
                s.node(v).kind=="Call" && s.role(v,"callee").is_some_and(|c|self.r.native_builtin(child(c),"raw_data"))
                    && matches!(s.group(v,"args"),[arg] if self.string_element(child(*arg),depth+1))
            })) {return true;}
        if n.kind=="Binary" && matches!(n.op.as_str(),"in"|"not_in") {
            if let (Some(l),Some(r))=(s.role(at.node,"left").map(child),s.role(at.node,"right").map(child)) {
                if self.fixed_literal(r) && self.text_comparison_arg(l,depth+1)
                    && s.group(r.node,"elems").iter().all(|&v| self.shapes.constant_text(child(v),depth+1)) {return true}
                if self.local(r,Local::TextKeyMap) {return self.text_comparison_arg(l,depth+1)}
                if self.local(r,Local::ArrayOwner) || s.node(r.node).kind=="Slice"
                    && s.role(r.node,"expr").is_some_and(|v|self.readable_sequence(child(v)))
                    && ["low","high"].iter().all(|k|s.role(r.node,k).is_none_or(|v|self.assertion_operand(child(v),depth+1))) {
                    return self.assertion_operand(l,depth+1);
                }
                if matches!(s.node(r.node).op.as_str(),"..<"|"..=") && self.text_comparison_arg(l,depth+1) {
                    return ["left","right"].iter().all(|k|s.role(r.node,k).is_some_and(|v|self.text_comparison_arg(child(v),depth+1)));
                }
            }
        }
        if n.kind=="Binary" && self.basic_comparison(at,depth+1){return true}
        if n.kind=="Selector" && (self.inline_constant_field(at,depth+1).is_some()
            || self.math && self.shapes.literal(at,depth+1)
            || s.role(at.node,"expr").is_some_and(|v|self.local(child(v),Local::Scalar)
                || s.node(v).kind=="Call" && self.read_formula(child(v),depth+1))) {
            return true;
        }
        if s.thor && self.numbers && self.isolate_flags(|c|c.number_predicate(at,depth+1)) {
            self.uses_runtime=true;
            return true;
        }
        match n.kind.as_str() {
            "Ident" => {
                if self.local(at, Local::Scalar) {
                    // Includes the read of a constant spliced out of a
                    // compile-time branch, not the rest of the branch.
                    if !self.coverage.pending.is_empty() && self.r.symbol(at).is_some_and(|i|self.r.symbols[i].constant) {
                        self.coverage.checked(at);
                    }
                    return true;
                }
                self.local(at, Local::Array)
                    || self.flag_decl(at).is_some()
                    || self.shapes.literal(at, depth + 1)
            }
            "Index" => {
                s.role(at.node, "expr")
                    .is_some_and(|v| self.readable_sequence(child(v))
                        || s.node(v).kind=="Selector" && self.inline_constant_field(child(v),depth+1).is_some()
                        || s.node(v).kind=="Literal" && s.node(v).op=="string" || self.materialized_field(child(v), true, depth + 1)
                        || matches!(s.node(v).kind.as_str(),"Call"|"Index") && self.assertion_operand(child(v),depth+1))
                    && s.role(at.node, "index")
                        .is_some_and(|v| self.immediate(child(v),depth+1) || self.assertion_operand(child(v), depth + 1))
            }
            "Compound" if self.fixed_literal(at) => {
                s.role(at.node, "type")
                    .is_none_or(|t| self.shapes.plain(child(t), depth + 1))
                    && s.group(at.node, "elems")
                        .iter()
                        .all(|&v| self.assertion_operand(child(v), depth + 1))
            }
            "Literal" => matches!(n.op.as_str(), "integer" | "float" | "rune"),
            "Ternary" => {
                let Some(cond) = s.role(at.node,"cond").map(child) else {return false};
                self.assertion_operand(cond,depth+1)
                    && (self.r.native_builtin(cond,"false") || s.role(at.node,"x").is_some_and(|v|self.assertion_operand(child(v),depth+1)))
                    && (self.r.native_builtin(cond,"true") || s.role(at.node,"y").is_some_and(|v|self.assertion_operand(child(v),depth+1)))
            }
            "Paren" | "Unary" if n.kind == "Paren" || matches!(n.op.as_str(), "!" | "+" | "-") => s
                .role(at.node, "expr")
                .is_some_and(|v| self.immediate(child(v),depth+1) || self.assertion_operand(child(v), depth + 1)),
            "Cast" if n.op == "transmute" => {
                s.role(at.node,"type").is_some_and(|v| self.numeric_type(child(v)))
                    && s.role(at.node,"expr").is_some_and(|v| s.node(v).kind=="Selector"
                        && self.inline_constant_field(child(v),depth+1).is_some_and(|ty|self.numeric_type(ty)))
            }
            "Binary" if matches!(n.op.as_str(), "==" | "!=")
                && s.role(at.node,"left").is_some_and(|v| self.local(child(v),Local::ReadError))
                && s.role(at.node,"right").is_some_and(|v| self.r.native_builtin(child(v),"nil")) => true,
            "Binary"
                if matches!(n.op.as_str(), "==" | "!=")
                    && s.role(at.node, "right")
                        .is_some_and(|v| self.numeric_type(child(v))
                            || s.node(v).kind=="ArrayType" && self.shapes.plain(child(v),depth+1)) =>
            {
                s.role(at.node, "left").is_some_and(|v| {
                    s.node(v).kind == "Call"
                        && s.role(v, "callee")
                            .is_some_and(|c| self.r.native_builtin(child(c), "type_of"))
                        && matches!(s.group(v, "args"), [x] if self.assertion_operand(child(*x), depth+1))
                })
            }
            "Binary"
                if matches!(n.op.as_str(), "==" | "!=")
                    && s.role(at.node, "right")
                        .is_some_and(|v| self.text_comparison_arg(child(v), depth + 1)) =>
            {
                s.role(at.node, "left")
                    .is_some_and(|v| self.text_comparison_arg(child(v), depth + 1))
            }
            "Binary"
                if matches!(
                    n.op.as_str(),
                    "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" | "in" | "not_in" | "..<" | "..=" | "+" | "-" | "*" | "/" | "%" | "%%" | "**" | "<<" | ">>"
                ) =>
            {
                ["left", "right"].iter().all(|key| {
                    s.role(at.node, key)
                        .is_some_and(|v| self.immediate(child(v), depth+1) || self.assertion_operand(child(v), depth + 1))
                })
            }
            "Call" => {
                let Some(callee) = s.role(at.node, "callee").map(child) else {
                    return false;
                };
                let args = s.group(at.node, "args");
                if s.node(callee.node).kind=="Directive" && s.text(callee.node)=="#exists" {
                    return matches!(args,[v] if s.node(*v).kind=="Literal" && s.node(*v).op=="string");
                }
                if self.math && self.shapes.math_arity(callee,depth+1)==Some(args.len()) {
                    return args.iter().all(|&n|self.assertion_operand(child(n),depth+1));
                }
                if self.local(callee,Local::InlineNumberType) {
                    return matches!(args,[arg] if self.assertion_operand(child(*arg),depth+1));
                }
                if (self.r.native_builtin(callee,"size_of") || self.r.native_builtin(callee,"align_of"))
                    && matches!(args,[_]) {return true;}
                if self.read_formula(at,depth+1) {return true;}
                if self.basic_scalar(at,callee,depth+1,true) || self.library_read(at, callee, depth + 1) { return true; }
                if self.r.native_builtin(callee, "len") {
                    if let [v]=args {
                        if s.node(*v).kind=="Slice" && s.role(*v,"expr").is_some_and(|t|self.elidable_text(child(t),depth+1))
                            && ["low","high","max"].iter().all(|k|s.role(*v,k).is_none_or(|a|self.assertion_operand(child(a),depth+1))) {
                            self.uses_runtime=true;
                            return true;
                        }
                    }
                    return matches!(args, [v] if self.local(child(*v),Local::TextParts)
                        || self.local(child(*v),Local::ByteView) || self.bytes(child(*v)) || self.argument_list(child(*v))
                        || self.live_text_list(child(*v)) || self.local(child(*v),Local::TextView) || self.local(child(*v),Local::StaticWords) || self.local(child(*v),Local::Text) || self.local(child(*v),Local::OwnedText)
                        || self.readable_sequence(child(*v)) || self.fixed_storage(child(*v),depth+1).is_some() || self.materialized_field(child(*v),true,depth+1)
                        || self.local(child(*v),Local::PlainSet));
                }
                if matches!(s.text(callee.node), "min" | "max") {
                    if self.reduction(at, depth + 1, true) {
                        return true;
                    }
                    if self.r.native_builtin(callee, s.text(callee.node)) {
                        return matches!(args, [ty] if values::number(self.r, child(*ty)))
                            || args.len() >= 2
                                && args.iter().all(|&v| self.assertion_operand(child(v), depth + 1));
                    }
                }
                if let Some(proc) = self.called_body(at, depth + 1) {
                    if self.numbers && self.native_formula(proc,at,depth+1) {return true;}
                    return self.r.sources[proc.file].node(proc.node).data["pure"] == true
                        && s.group(at.node, "args")
                            .iter()
                            .all(|n| self.read_input(child(*n), depth + 1))
                        && self.checked_fn_call(proc, at, depth + 1, false).is_some();
                }
                self.numeric_type(callee)
                    && matches!(args,[v] if self.assertion_operand(child(*v),depth+1))
            }
            _ => false,
        }
    }

    fn stmt(&mut self, at: Ref, depth: usize) -> bool {
        let result = self.stmt_proof(at, depth);
        if result && self.cleanup.is_some(){self.cleanup_statement(at);}
        if result && !self.coverage.pending.is_empty() {
            // Specialized statement contracts can validate an entire call
            // without visiting expr(). Only credit the direct operation.
            let s = &self.r.sources[at.file];
            let stmt = if s.node(at.node).kind == "Defer" { s.role(at.node, "stmt") } else { Some(at.node) };
            if let Some(call) = stmt.filter(|&v| s.node(v).kind == "ExpressionStatement")
                .and_then(|v| s.role(v, "expr")) {
                self.coverage.checked(Ref {node: call, ..at});
            }
            self.coverage.checked(at);
        }
        result
    }
    fn stmt_proof(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let kind = s.node(at.node).kind.as_str();
        // A break may bypass the remaining writes/guards. Case facts must
        // also be independent of the order in which switch arms are visited.
        if matches!(kind, "Switch" | "TypeSwitch" | "Case") || s.role(at.node, "label").is_some() {
            return self.isolate_flags(|check| check.stmt_inner(at, depth));
        }
        let ok = self.stmt_inner(at, depth);
        if ok && kind == "Return" {
            self.fallthrough = false;
        }
        ok
    }
    fn isolate_flags(&mut self, f: impl FnOnce(&mut Self) -> bool) -> bool {
        let entry = self.flags.facts;
        let previous = std::mem::take(&mut self.flags.writes);
        let ok = f(self);
        self.fallthrough = true;
        self.flags.facts = entry;
        self.flags.facts.forget(self.flags.writes);
        self.flags.writes |= previous;
        ok
    }
    fn stmt_inner(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |key| s.role(at.node, key).map(|node| Ref { node, ..at });
        if self.registry.as_ref().is_some_and(|reg| reg.statement(at)) {
            self.uses_runtime = true;
            return true;
        }
        if matches!(n.kind.as_str(),"When"|"CompileSwitch") && self.pending_resets==0 {
            if let Some((name,kind))=self.join_constants(at,depth+1) {
                return self.bind(&name,kind);
            }
            if n.kind=="When" && self.when_checks(at,depth+1) {return true;}
        }
        if n.kind=="Block" && self.pending_resets==0 {
            if let Some(ok)=self.scoped_allocator_block(at,depth+1){return ok}
        }
        if self.pending_resets == 0 && n.kind == "Range" {
            if let Some(ok) = self.release_strings(at, depth + 1) { return ok; }
        }
        if n.kind == "ExpressionStatement" || self.pending_resets != 0 {
            if let Some(ok) = self.array_reset(at, depth) {
                return ok;
            }
        }
        if self.raylib && n.kind=="If" {if let Some(ok)=self.resource_guard(at,depth+1){return ok}}
        match n.kind.as_str() {
            "Block" | "For" | "Range" | "If" | "When" => {
                let mark = self.declared.len();
                let using = self.using_ray;
                let outer_fps = self.fps_on_exit;
                let is_loop = matches!(n.kind.as_str(), "For" | "Range");
                let break_target = is_loop || s.role(at.node, "label").is_some();
                if break_target {
                    self.loop_phases.push((at, self.window))
                }
                let mut jobs = parallel::Workers::default();
                let verified = match n.kind.as_str() {
                    "Block" => n.children.iter().all(|node| {
                        if !self.fallthrough {return true;}
                        let next=Ref {node:*node,..at};
                        if self.window==Window::Pending {
                            if s.node(*node).kind=="Other" && comment_group(s,*node) { return true; }
                            if !self.ready_guard(next) {
                                self.note(next,"Window creation can fail. The window contract requires an IsWindowReady check with an early return before continuing.");
                                return false;
                            }
                            self.window=Window::Ready;
                            return true;
                        }
                        if self.pending_resets == 0 && (self.thread || !jobs.is_empty()) {
                            if let Some(ok) = self.worker_statement(next, &mut jobs, depth+1) { return ok; }
                        }
                        let ok=self.stmt(next,depth+1);
                        if ok {
                            // A successful alternative can supersede a failed tentative contract.
                            self.gap = None;
                            self.shapes.exhausted = None;
                        } else {
                            self.note(next,"The statement requires a storage or control-flow contract outside the bounded proof. Split the operation into a helper with explicit inputs and cleanup on every returning path.");
                        }
                        ok
                    }) && jobs.is_empty(),
                    // Compile-time statements splice their declarations into
                    // the surrounding scope. Only admit branches without
                    // bindings or defers and verify both configurations.
                    "When" => ["body", "else"].iter().all(|k| child(k).is_none_or(|arm|
                        s.node(arm.node).kind=="Block" && s.node(arm.node).children.iter().all(|&id|
                            s.node(id).kind=="ExpressionStatement" || comment_group(s,id))))
                        && self.flag_if(at,depth),
                    "If" => self.flag_if(at, depth),
                    _ => self.flag_loop(at, depth),
                };
                if break_target {
                    self.loop_phases.pop();
                }
                if self.fps_on_exit != outer_fps && n.kind == "Block" && s.text(at.node).starts_with('{') {
                    self.fps_on_exit = outer_fps;
                }
                self.using_ray = using;
                self.restore(mark);
                verified && self.pending_resets == 0
            }
            "TypeSwitch" => {
                let [binding] = s.group(at.node, "names") else {
                    return false;
                };
                let by_ref = s.node(*binding).kind == "Unary" && s.node(*binding).op == "&";
                let name = if by_ref {
                    s.role(*binding, "expr").unwrap_or(*binding)
                } else {
                    *binding
                };
                if s.node(name).kind != "Ident"
                    || !child("expr").is_some_and(|v| {
                        if by_ref {
                            self.place(v, depth + 1)
                        } else {
                            self.expr(v, depth + 1)
                        }
                    })
                {
                    return false;
                }
                let Some(body) = child("body") else { return false };
                let mark = self.declared.len();
                let previous = self.switch_phase.replace(self.window);
                let ok = self.bind(s.text(name),Local::Scalar) && s.node(body.node).children.iter().all(|case| {
                    let labels = s.group(*case,"types");
                    s.node(*case).kind == "Case" && labels.len() == 1 && self.shapes.plain(Ref{node:labels[0],..at},depth+1)
                        && s.group(*case,"body").iter().all(|stmt| {
                            // A by-reference arm may only return or write its own payload from a literal.
                            // No call or write through a second alias may change the active tag.
                            (!by_ref || s.node(*stmt).kind == "Return" && s.group(*stmt,"values").is_empty()
                                || s.node(*stmt).kind == "Assignment" && matches!(s.group(*stmt,"lhs"),[dest] if
                                    s.node(*dest).kind == "Index" && s.role(*dest,"expr").is_some_and(|b|s.text(b)==s.text(name))
                                    && s.role(*dest,"index").is_some_and(|n| self.local(Ref{node:n,..at},Local::Scalar)))
                                    && matches!(s.group(*stmt,"rhs"),[v] if self.shapes.literal(Ref{node:*v,..at},depth+1)))
                            && self.scoped_stmt(Ref{node:*stmt,..at},depth+1)
                        })
                });
                self.restore(mark);
                self.switch_phase = previous;
                ok
            }
            "Switch" => {
                let mark = self.declared.len();
                let phase = self.window;
                let previous = self.switch_phase.replace(phase);
                let ok = child("init").is_none_or(|v| self.stmt(v, depth + 1) && self.window == phase)
                    && child("expr").is_none_or(|v| {
                        self.expr(v, depth + 1) || self.text_value(v, depth + 1) || self.local(v, Local::ReadError)
                    })
                    && child("body").is_some_and(|body| {
                        s.node(body.node).kind == "Block"
                            && s.node(body.node).children.iter().all(|node| {
                                s.node(*node).kind == "Case" && self.scoped_stmt(Ref { node: *node, ..at }, depth + 1)
                            })
                    });
                self.switch_phase = previous;
                self.restore(mark);
                ok
            }
            "Case" => {
                s.group(at.node, "types").iter().all(|node| {
                    let v = Ref { node: *node, ..at };
                    self.expr(v, depth + 1) || self.text_value(v, depth + 1) || self.r.native_builtin(v, "nil")
                }) && s
                    .group(at.node, "body")
                    .iter()
                    .all(|node| self.stmt(Ref { node: *node, ..at }, depth + 1))
            }
            "Using" => {
                let valid = matches!(s.group(at.node,"values"),[v] if s.node(*v).kind=="Ident" && self.r.lookup(Ref{node:*v,..at},s.text(*v)).is_none()
                    && self.r.namespace_imports(at.file,s.text(*v))==["vendor:raylib"])
                    && self.raylib;
                if valid {
                    self.using_ray = true;
                    return true;
                }
                matches!(s.group(at.node,"values"), [v] if self.local(Ref{node:*v,..at}, Local::Scalar)
                    && {self.promoted.insert(Ref{node:*v,..at}); true})
            }
            "Other" => {
                let target = || {
                    s.ancestors(at.node).find(|id| {
                        let k = s.node(*id).kind.as_str();
                        if let Some(label) = s.role(at.node, "label") {
                            return matches!(k, "For" | "Range" | "Switch" | "Block" | "If")
                                && s.role(*id, "label").is_some_and(|l| s.text(l) == s.text(label));
                        }
                        matches!(k, "For" | "Range") || k == "Switch" && n.op == "break"
                    })
                };
                comment_group(s, at.node)
                    || matches!(n.op.as_str(), "break" | "continue")
                        && target().is_some_and(|node| self.loop_phases.contains(&(Ref { node, ..at }, self.window)))
                    || s.text(at.node) == "break"
                        && self.switch_phase == Some(self.window)
                        && s.ancestors(at.node)
                            .find(|id| matches!(s.node(*id).kind.as_str(), "Switch" | "Range" | "For" | "Procedure"))
                            .is_some_and(|id| s.node(id).kind == "Switch")
            }
            "Declaration" => {
                if self.has_sets {if let Some(ok)=self.bind_set(at,depth+1) {return ok;}}
                let names = s.group(at.node, "names");
                let values = s.group(at.node, "values");
                if let ([name], [], Some(ty))=(names,values,child("type")) {
                    if n.mutable && s.node(ty.node).kind=="DynamicArrayType" && s.node(ty.node).op.is_empty()
                        && s.role(ty.node,"capacity").is_none() && s.role(ty.node,"elem").is_some_and(|node|self.r.native_builtin(Ref{node,..at},"string"))
                        && plain_local_attributes(s,at.node) && crate::scoped::names(s,at.node).is_empty(){
                        return self.bind(s.text(*name),Local::TextList(0,0));
                    }
                    if n.mutable && self.r.native_builtin(ty,"string") && plain_local_attributes(s,at.node) && crate::scoped::names(s,at.node).is_empty(){
                        return self.bind(s.text(*name),Local::EmptyString);
                    }
                    if self.local(ty,Local::ClosedType) && plain_local_attributes(s,at.node) && crate::scoped::names(s,at.node).is_empty() {
                        return self.bind(s.text(*name),Local::ClosedRecord);
                    }
                }
                if let ([name],[id],None)=(names,values,child("type")) {
                    let v=Ref{node:*id,..at};
                    if plain_local_attributes(s,at.node) && crate::scoped::names(s,at.node).is_empty() {
                        if !n.mutable && !n.immutable {
                            if let Some(kind)=self.selected_constant(v,depth+1){return self.bind(s.text(*name),kind);}
                            if values::number(self.r,v) || s.node(*id).kind=="DistinctType"
                                && s.role(*id,"type").is_some_and(|node|values::number(self.r,Ref{node,..at})) {
                                return self.bind(s.text(*name),Local::InlineNumberType);
                            }
                            if s.node(*id).kind=="StructType" && self.closed_layout(at,v,depth+1) {
                                return self.bind(s.text(*name),Local::ClosedType);
                            }
                        } else if s.node(*id).kind=="Call" && self.closed_slice(v,depth+1) {
                            return self.bind(s.text(*name),Local::ClosedSlice);
                        }
                        if s.node(*id).kind=="Slice" && s.role(*id,"expr").is_some_and(|node|self.local(Ref{node,..at},Local::OwnedText))
                            && ["low","high","max"].iter().all(|k|s.role(*id,k).is_none_or(|node|self.assertion_operand(Ref{node,..at},depth+1))){
                            // Owner stays live until scope exit. This binding can
                            // only read those bytes and cannot be deleted.
                            return self.bind(s.text(*name),Local::TextView);
                        }
                        if (n.immutable || n.mutable) && s.node(*id).kind=="Unary" && s.node(*id).op=="&"
                            && s.role(*id,"expr").is_some_and(|node|{
                                let local=Ref{node,..at};
                                self.local(local,Local::Scalar) && self.shapes.resolved_inline(local,None,depth+1)
                            }) {
                            // A fixed address of a live, reference-free enclosing
                            // local. The binding cannot be aimed at a new owner.
                            return self.bind(s.text(*name),Local::Borrow);
                        }
                        if self.context_allocator(v) {return self.bind(s.text(*name),Local::AllocatorSnapshot)}
                        if self.local(v,Local::StaticWords) || s.node(*id).op=="++" && !n.mutable && !n.immutable
                            && self.shapes.concat(v,true,depth+1) {
                            return self.bind(s.text(*name),Local::StaticWords);
                        }
                        if self.local(v, Local::Array) || s.node(*id).op=="++" && self.shapes.concat(v,false,depth+1) {
                            return self.bind(s.text(*name),Local::Array);
                        }
                    }
                }
                if let ([name],[call],None)=(names,values,child("type")) {
                    let site=Ref{node:*call,..at};
                    if s.node(*call).kind=="Call" && s.role(*call,"callee").is_some_and(|id|
                        matches!(s.text(id).rsplit('.').next(),Some("format"|"group_integer")))
                        && plain_local_attributes(s,at.node) && crate::scoped::names(s,at.node).is_empty()
                        && self.format_string(site,depth+1) {
                        self.uses_runtime=true;
                        self.coverage.checked(site);
                        return self.bind(s.text(*name),Local::OwnedText);
                    }
                }
                if let ([name], [], Some(ty)) = (names, values, child("type")) {
                    if s.node(ty.node).kind == "MapType" && plain_local_attributes(s, at.node)
                        && crate::scoped::names(s, at.node).is_empty() {
                        if s.role(ty.node,"key").is_some_and(|node|self.r.native_builtin(Ref{node,..at},"string"))
                            && s.role(ty.node,"value").is_some_and(|node|values::number(self.r,Ref{node,..at})) {
                            return self.bind(s.text(*name), Local::TextKeyMap);
                        }
                        if let Some(kind) = self.map_shape(ty) { return self.bind(s.text(*name), kind); }
                    }
                    if (s.node(ty.node).kind=="MapType" || s.node(ty.node).kind=="Ident" && values::constant(self.r,ty)
                        .is_some_and(|t|matches!(self.r.sources[t.file].node(t.node).kind.as_str(),"Ident"|"MapType")))
                        && plain_local_attributes(s,at.node)
                        && crate::scoped::names(s,at.node).is_empty() && self.inline_map(ty,depth+1).is_some() {
                        return self.bind(s.text(*name),Local::PlainMap);
                    }
                }
                if let [v]=values {
                    if names.len()>1 && child("type").is_none() && plain_local_attributes(s,at.node)
                        && crate::scoped::names(s,at.node).is_empty() {
                        let value=Ref{node:*v,..at};
                        if s.node(*v).kind=="SwitchExpr" {return self.result_bindings(value,names,true,depth+1);}
                        if (n.mutable || n.immutable) && self.checked_tuple(value,names.len(),depth+1).is_some(){
                            return names.iter().all(|&id|s.node(id).kind=="Ident" && (s.text(id)=="_"||self.bind(s.text(id),Local::Scalar)));
                        }
                        if n.mutable || n.immutable {
                            if let Some(layout) = self.checked_owner_tuple(value, names.len(), depth + 1) {
                                return names.iter().zip(layout).all(|(&id,kind)| {
                                    s.node(id).kind == "Ident" && if s.text(id) == "_" {
                                        kind == Local::Scalar
                                    } else {
                                        self.bind(s.text(id),kind)
                                    }
                                });
                            }
                        }
                        if matches!(s.node(*v).kind.as_str(),"Paren"|"OrPanic") {
                            if let Some(ok) = self.optional_view(value,names,depth+1) { return ok; }
                        }
                        if let [owner, status] = names {
                            if let Some(ok)=self.basic_pair(value,*owner,*status,depth+1){return ok}
                            if s.node(*v).kind=="Call" && s.role(*v,"callee").is_some_and(|node|self.r.native_builtin(Ref{node,..at},"make"))
                                && self.flat_storage(value,depth+1)==Some(Local::SliceOwner) {
                                return self.bind(s.text(*owner),Local::SliceOwner)
                                    && (s.text(*status)=="_" || self.bind(s.text(*status),Local::ReadError));
                            }
                        }
                        if s.node(*v).kind=="Call" && self.called_body(value,depth+1).is_some_and(|p|{
                            let src=&self.r.sources[p.file];
                            src.role(p.node,"type").and_then(|t|src.role(t,"results")).is_some_and(|list|
                                src.node(list).children.iter().any(|&f|src.role(f,"type")
                                    .is_some_and(|node|self.r.native_builtin(Ref{node,..p},"string"))))
                        }) {return self.result_bindings(value,names,true,depth+1);}
                    }
                }
                if self.numbers && s.thor && plain_local_attributes(s,at.node) && crate::scoped::names(s,at.node).is_empty() {
                    if let Some(ok)=self.number_binding(at,names,values,depth+1) {return ok;}
                }
                if let [v] = values {
                    if child("type").is_none() && plain_local_attributes(s,at.node) && crate::scoped::names(s,at.node).is_empty()
                        && (self.is_tuple_default(Ref{node:*v,..at}) || names.len()>1 && s.thor && matches!(s.node(*v).kind.as_str(),"OrPanic"|"OrElse")) {
                        return self.tuple_bindings(Ref{node:*v,..at}, names, true, depth + 1);
                    }
                }
                if let ([name],[value],None)=(names,values,child("type")) {
                    let value=Ref{node:*value,..at};
                    if s.group(at.node,"attributes").is_empty() && crate::scoped::names(s,at.node).is_empty() && s.node(*name).kind=="Ident"
                        && self.buffer_format(value,depth+1) {return self.bind(s.text(*name),Local::FormattedText)}
                }
                if let ([name], [value], None) = (names, values, child("type")) {
                    if s.group(at.node,"attributes").is_empty() && s.node(*name).kind == "Ident" {
                        let value = Ref {node:*value, ..at};
                        let kind = self.collection_literal(value, depth + 1)
                            .or_else(||self.joined_result(value,depth+1))
                            .or_else(||self.borrowed_rows(value,depth+1))
                            .or_else(||self.row_literal(value,depth+1).map(Local::LiteralRows))
                            .or_else(||self.materialized(value,depth+1))
                            .or_else(||self.basic_result(value,depth+1))
                            .or_else(||self.library_buffer(value, depth + 1)).or_else(||self.flat_storage(value,depth+1)).or_else(|| self.record_queue_init(value,depth+1)).or_else(||self.fresh_owner(value, depth+1))
                            .or_else(|| self.interpolation_fields(value,depth+1).then(|| {
                                self.uses_runtime=true;
                                Local::OwnedText
                            }))
                            .or_else(||self.batch_storage(value,depth+1))
                            .or_else(||crate::scoped::names(s,at.node).is_empty().then(||self.task_borrow(value,depth+1)).flatten())
                            .or_else(|| (self.map_call(value,false,depth+1)==Some(true)).then_some(Local::SliceOwner))
                            .or_else(|| crate::scoped::names(s,at.node).is_empty().then(|| self.action_jobs(value,depth+1)).flatten().map(Local::ExclusiveJobs))
                            .or_else(|| self.split_text_parts(value, depth+1).then_some(Local::TextParts));
                        if let Some(kind) = kind {
                            if kind==Local::Table && !crate::scoped::names(s,at.node).is_empty() {
                                // A shallow clone of a slice never owns its backing.
                                return false;
                            }
                            if !self.bind(s.text(*name),kind) {return false;}
                            if !crate::scoped::names(s,at.node).is_empty() {
                                self.deferred.insert(s.text(*name).to_owned());
                            }
                            return true;
                        }
                    }
                }
                if let ([name], [v], Some(ty)) = (names, values, child("type")) {
                    if (n.mutable || n.immutable) && s.node(*v).kind=="Compound"
                        && s.role(*v,"type").is_none() && plain_local_attributes(s,at.node)
                        && crate::scoped::names(s,at.node).is_empty() && self.plain_query(ty,depth+1).is_some()
                        && s.group(*v,"elems").iter().all(|&node|self.expr(Ref{node,..at},depth+1)){
                        return self.bind(s.text(*name),Local::Scalar)
                    }
                    // A local assigned a single checked target can be called through its
                    // alias. Neither rebinding nor taking its address is a plain operation.
                    if (n.mutable || n.immutable) && plain_local_attributes(s, at.node)
                        && crate::scoped::names(s,at.node).is_empty() && s.node(*v).kind == "Ident"
                        && self.callback_type(ty,depth+1) {
                        let arg=Ref{node:*v,..at};
                        if let Some(target)=self.known_procedure(arg,depth+1) {
                            if self.proofs.is_some_and(|p|p.checked_monomorphic(target))
                                && self.r.sources[target.file].node(target.node).data["pure"]==true
                                || self.job_formula(target,0,depth+1).is_some() {
                                let binding = Ref { node: *name, ..at };
                                return self.bind(s.text(*name), Local::KnownCallback { binding, target });
                            }
                        }
                    }
                    if self.proofs.is_some() && (n.mutable || n.immutable) && plain_local_attributes(s, at.node)
                        && crate::scoped::names(s, at.node).is_empty() && s.node(*name).kind == "Ident"
                        && matches!(s.node(ty.node).kind.as_str(), "ProcedureType" | "Ident")
                        && s.node(*v).kind == "Ident" {
                        if let Some(sig) = self.pure_callback_signature(ty, depth + 1) {
                            return self.pure_callback_input(Ref {node:*v, ..at}, sig, &Default::default(), depth + 1)
                                && self.bind(s.text(*name), Local::PureCallback(sig));
                        }
                    }
                }
                if let ([name], [v], None) = (names, values, child("type")) {
                    let value = Ref {node:*v, ..at};
                    if (n.mutable || n.immutable) && s.node(*v).kind == "Compound"
                        && self.fixed_literal(value)
                        && plain_local_attributes(s, at.node) && crate::scoped::names(s, at.node).is_empty()
                        && self.expr(value, depth + 1) {
                        return self.bind(s.text(*name), Local::Array);
                    }
                    if (n.immutable || n.mutable) && s.node(*v).kind == "Compound" && s.group(at.node,"attributes").is_empty()
                        && crate::scoped::names(s,at.node).is_empty() && s.role(*v,"type").is_some_and(|ty|
                            s.node(ty).kind=="ArrayType" && s.node(ty).op.is_empty() && s.role(ty,"len").is_none()
                            && s.role(ty,"elem").is_some_and(|e| self.r.native_builtin(Ref{node:e,..at},"string"))
                            && s.group(*v,"elems").iter().all(|e|self.step(Ref{node:*e,..at},depth+1)
                                && s.node(*e).kind=="Literal" && s.node(*e).op=="string")) {
                        return self.bind(s.text(*name), Local::LiteralTexts);
                    }
                    if n.immutable && s.node(*v).kind == "Compound" && s.group(at.node,"attributes").is_empty()
                        && crate::scoped::names(s,at.node).is_empty() && self.shapes.table(value,depth+1) {
                        return self.bind(s.text(*name), Local::LiteralColumn);
                    }
                }
                if matches!(s.group(at.node,"attributes"),[attr] if matches!(s.text(*attr),"@static"|"@(static)")) {
                    return names.len()==1 && crate::scoped::names(s,at.node).is_empty()
                        && child("type").is_none_or(|t|values::number(self.r,t))
                        && matches!(values,[v] if s.node(*v).kind=="Literal" && matches!(s.node(*v).op.as_str(),"integer"|"float"|"rune"))
                        && self.bind(s.text(names[0]),Local::StaticValue);
                }
                if names.is_empty()
                    || !crate::scoped::names(s, at.node).is_empty()
                    || !plain_local_attributes(s, at.node)
                    || names.iter().any(|id| s.node(*id).kind != "Ident")
                {
                    return false;
                }
                // Table values permit borrowed reads only. Neither a header
                // replacement nor a release is a plain-value operation.
                if names.len() == 1 && (n.mutable || n.immutable)
                    && (values.is_empty() && child("type").is_some_and(|ty| self.flat_slice_type(ty, depth+1))
                        || matches!(values, [v] if child("type").is_none() && s.node(*v).kind == "Compound"
                            && self.shapes.table(Ref {node:*v, ..at}, depth+1))) {
                    return self.bind(s.text(names[0]), Local::Table);
                }
                if let ([name], [v], None) = (names, values, child("type")) {
                    let mut source = Ref { node: *v, ..at };
                    if s.node(*v).kind == "WhenExpr" {
                        let Some(selected) = s.role(*v,"cond").and_then(|node|self.r.condition(Ref{node,..at})) else {return false};
                        let Some(v) = s.role(*v, if selected {"x"} else {"y"}) else {return false};
                        source.node = v;
                    }
                    if self.local(source,Local::ReadError) {
                        return self.bind(s.text(*name),Local::ReadError);
                    }
                    if let Some(kind) = self.returned_view(source, Ref{node:*name,..at}, depth+1) {
                        return self.bind(s.text(*name),kind);
                    }
                }
                if self.has_nested_arrays {
                    if let ([name],[v],None)=(names,values,child("type")) {
                        let v=Ref{node:*v,..at};
                        if s.node(v.node).kind=="Compound" {
                            if let Some(t)=s.role(v.node,"type").and_then(|node|self.nested_record_type(Ref{node,..at},depth+1)) {
                                return self.empty_record_value(v,t,depth+1) && self.bind(s.text(*name),Local::NestedOwner(t))
                            }
                        }
                    }
                }
                if self.raylib {
                    if let ([name],[v],None)=(names,values,child("type")) {
                        if self.image_pixels(Ref{node:*v,..at}){return self.bind(s.text(*name),Local::PixelView)}
                        if let Some(kind)=self.ray_resource(Ref{node:*v,..at},depth+1) {return self.bind(s.text(*name),kind)}
                    }
                }
                if let ([name], [value], None) = (names,values,child("type")) {
                    if s.node(*value).kind=="ProcedureType" && !n.mutable && !n.immutable {
                        return self.bind(s.text(*name),Local::LocalType);
                    }
                    if s.node(*value).kind=="Procedure" && n.immutable {
                        return self.bind(s.text(*name),Local::Procedure);
                    }
                }
                if !n.mutable && !n.immutable && names.len()==1 && matches!(values,[v] if
                    s.node(*v).kind=="Binary" && self.static_text_len(Ref{node:*v,..at},depth+1).is_some()
                    || s.node(*v).kind=="Call" && child("type").is_none() && self.shapes.constant_text(Ref{node:*v,..at},depth+1)) {
                    return self.bind(s.text(names[0]),Local::Text);
                }
                if !n.mutable && !n.immutable && matches!(values,[v] if matches!(s.node(*v).kind.as_str(),"StructType"|"EnumType")) {
                    let ty=Ref {node:values[0], ..at};
                    return names.len() == 1 && (self.shapes.plain(ty, depth+1) || self.row_layout(ty,depth+1).is_some())
                        && self.bind(s.text(names[0]), Local::LocalType);
                }
                if !n.mutable
                    && !n.immutable
                    && names.len() == 1
                    && matches!(values, [value] if matches!(s.node(*value).kind.as_str(), "Ident" | "Selector" | "Paren")
                        && (self.r.native_builtin_alias(Ref { node: *value, ..at }, "expand_values")
                            || self.shapes.procedure(Ref{node:*value,..at},depth+1).is_some()))
                {
                    return self.bind(s.text(names[0]), Local::Procedure);
                }
                if !n.mutable
                    && !n.immutable
                    && matches!(values, [v] if s.node(*v).kind == "Procedure")
                    && names.len() == 1
                {
                    return self.bind(s.text(names[0]), Local::Procedure);
                }

                if let [name] = names {
                    if values.is_empty() && child("type").is_some_and(|v| self.r.library_member(v,"core:strings").as_deref()==Some("Builder")) {
                        return self.bind(s.text(*name),Local::Builder);
                    }
                    if values.is_empty() && child("type").is_some_and(|v| s.text(v.node).ends_with("Arena")
                        && self.r.library_member(v, "core:mem/virtual").as_deref() == Some("Arena")) {
                        return self.bind(s.text(*name), Local::EmptyArena);
                    }
                    if matches!(values,[v] if child("type").is_none() && self.arena_slice(Ref {node:*v, ..at}, depth+1)) {
                        return self.bind(s.text(*name), Local::ArenaSlice);
                    }
                    if values.is_empty() && child("type").is_some_and(|v| self.pointer_queue_type(v, depth + 1)) {
                        return self.bind(s.text(*name), Local::PointerQueue);
                    }
                    if let ([v], None) = (values, child("type")) {
                        if let Some(region) = self.element_region(Ref { node:*v, ..at }, depth + 1) {
                            return self.bind(s.text(*name), Local::Element(region));
                        }
                    }
                }
                if names.len() == 1 && values.is_empty() && child("type").is_some_and(|t| self.owned_array_type(t, depth + 1)) {
                    return self.bind(s.text(names[0]), Local::ArrayOwner);
                }
                if let ([name], [], Some(t)) = (names, values, child("type")) {
                    if let Some(elem)=self.nested_array_element(t,depth+1) {
                        self.has_nested_arrays=true;
                        return self.bind(s.text(*name),Local::NestedArray(elem));
                    }
                }
                if !n.mutable
                    && !n.immutable
                    && names.len() == 1
                    && matches!(values,[v] if self.shapes.table(Ref{node:*v,..at},depth+1))
                {
                    return self.bind(s.text(names[0]), Local::Table);
                }
                if self.raylib && child("type").is_none() && names.len() == 1 && values.len() == 1 {
                    let v = values[0];
                    if s.node(v).kind == "Compound"
                        && s.role(v, "type").is_some_and(|t| {
                            s.node(t).kind == "ArrayType"
                                && s.node(t).op.is_empty()
                                && s.role(t, "len").is_none()
                                && s.role(t, "elem")
                                    .is_some_and(|e| self.r.native_builtin(Ref { node: e, ..at }, "cstring"))
                        })
                        && s.group(v, "elems")
                            .iter()
                            .all(|n| self.static_text(Ref { node: *n, ..at }, depth + 1))
                    {
                        return self.bind(s.text(names[0]), Local::CStringTable);
                    }
                }
                if let ([name], [call], None) = (names, values, child("type")) {
                    if self.inline_zip(Ref {node:*call, ..at}, depth + 1) {
                        return self.bind(s.text(*name), Local::InlineZip);
                    }
                }
                if let Some(ok) = self.io_declaration(at, depth) {
                    return ok;
                }
                if self.raylib
                    && child("type").is_none()
                    && names.len() == values.len()
                    && values.iter().any(|v| self.label_address(Ref { node: *v, ..at }))
                {
                    // Check every initializer before binding any of the new names.
                    let mut kinds = Vec::with_capacity(names.len());
                    for &v in values {
                        let value = Ref { node: v, ..at };
                        if self.label_address(value) {
                            kinds.push(Local::BorrowedCstring);
                        } else if self.expr(value, depth + 1) {
                            kinds.push(Local::Scalar);
                        } else {
                            return false;
                        }
                    }
                    return names
                        .iter()
                        .zip(kinds)
                        .all(|(name, kind)| self.bind(s.text(*name), kind));
                }
                if let [name] = names {
                    if let [call] = values {
                        if self.raylib
                            && child("type").is_some_and(|t| self.r.native_builtin(t, "cstring"))
                            && self.retained_title(Ref { node: *call, ..at }, depth + 1)
                        {
                            return self.bind(s.text(*name), Local::BorrowedCstring);
                        }
                        if self.raylib
                            && child("type").is_none()
                            && self.formatted_cstring(Ref { node: *call, ..at }, depth + 1)
                        {
                            return self.bind(s.text(*name), Local::BorrowedCstring);
                        }
                        if child("type").is_none()
                            && s.node(*call).kind == "Call"
                            && s.role(*call, "callee").is_some_and(|node| {
                                self.r.library_member(Ref { node, ..at }, "core:fmt").as_deref() == Some("aprint")
                            })
                            && s.group(*call, "args").iter().all(|node| {
                                self.expr(Ref { node: *node, ..at }, depth + 1)
                                    || self.text_value(Ref { node: *node, ..at }, depth + 1)
                            })
                        {
                            return self.bind(s.text(*name), Local::OwnedText);
                        }
                    }
                    if values.is_empty()
                        && child("type").is_some_and(|t| {
                            s.node(t.node).kind == "ArrayType"
                                && s.node(t.node).op.is_empty()
                                && s.role(t.node, "len")
                                    .is_some_and(|id| self.shapes.literal(Ref { node: id, ..at }, depth + 1))
                                && s.role(t.node, "elem").is_some_and(|node| {
                                    self.r.native_builtin(Ref { node, ..at }, "byte")
                                        || self.r.native_builtin(Ref { node, ..at }, "u8")
                                })
                        })
                    {
                        let kind = if self.raylib {
                            self.window_buffer_kind(at, depth).unwrap_or(Local::Buffer)
                        } else {
                            Local::Buffer
                        };
                        return self.bind(s.text(*name), kind);
                    }
                    if self.raylib && child("type").is_none() {
                        if matches!(values,[v] if self.title_text(Ref{node:*v,..at},depth+1,false)) {
                            return self.bind(s.text(*name), Local::AsciiText);
                        }
                        if matches!(values,[v] if self.title_text(Ref{node:*v,..at},depth+1,true)) {
                            return self.bind(s.text(*name), Local::Text);
                        }
                    }
                    // Keep the stronger ASCII proof above for window titles.
                    // Otherwise join static string arms, including switches
                    // whose default terminates without yielding a value.
                    if let ([v], None) = (values, child("type")) {
                        if s.node(*v).kind == "SwitchExpr"
                            && plain_local_attributes(s, at.node)
                            && crate::scoped::names(s, at.node).is_empty()
                            && self.result_slots(Ref {node: *v, ..at}, 1, false, depth + 1).as_deref()
                                == Some(&[results::Slot::Text])
                        {
                            return self.bind(s.text(*name), Local::Text);
                        }
                    }
                    if child("type").is_none() && !self.zero_records.is_empty() {
                        if let [v]=values {
                            if let Some(ty)=self.record_part(Ref{node:*v,..at},depth+1).and_then(|ty|self.aggregate_definition(ty,depth+1)) {
                                if !self.shapes.plain(ty,depth+1) {return self.bind(s.text(*name),Local::Record(ty));}
                            }
                        }
                    }
                    if child("type").is_none() && matches!(values,[id] if self.text_value(Ref{node:*id,..at},depth+1)) {
                        return self.bind(s.text(*name), Local::Text);
                    }
                }
                if let Some(t) = child("type") {
                    if !self.shapes.plain(t, depth + 1)
                        && !(self.local(t, Local::NumericType) && self.active_types.as_ref()
                            .is_some_and(|types| arrays::numeric_binding(self.r, t, types))) {
                        if names.len()==1 && values.is_empty() && self.zero_record(t,depth+1)
                            && self.aggregate_definition(t,depth+1).is_some() {
                            let rooted=self.entry.file==at.file && s.node(at.node).parent==s.role(self.entry.node,"body");
                            return self.bind(s.text(names[0]), if rooted {Local::RecordRoot(t)} else {Local::Record(t)});
                        }
                        self.note(t, "Vet cannot establish that this local type contains only reference-free values or a supported owner.");
                        return false;
                    }
                }
                (values.is_empty() && child("type").is_some()
                    || !values.is_empty() && self.plain_values(at, values, names.len() == values.len()
                        || matches!(values,[v] if matches!(s.node(*v).kind.as_str(),"SwitchExpr"|"TypeAssertion"|"Call")), depth+1))
                    && names.iter().all(|id| {
                        let kind = if child("type").is_some_and(|v| s.node(v.node).kind == "ArrayType") {
                            Local::Array
                        } else {
                            Local::Scalar
                        };
                        s.node(*id).kind == "Ident"
                            && (self.bind(s.text(*id), kind)
                                || kind == Local::Scalar && self.local(Ref { node: *id, ..at }, Local::Scalar))
                    })
            }
            "Assignment" => {
                let lhs = s.group(at.node, "lhs");
                let rhs = s.group(at.node, "rhs");
                if n.op == "=" && matches!(lhs,[n] if s.text(*n)=="_")
                    && matches!(rhs,[v] if s.node(*v).kind=="Index" && self.text_value(Ref{node:*v,..at},depth+1)) {
                    return true;
                }
                if n.op=="=" && matches!(lhs,[n] if s.text(*n)=="_")
                    && matches!(rhs,[v] if s.node(*v).kind=="Ident" && matches!(self.locals.get(s.text(*v)),Some(Local::ShallowBig(..)))) {return true;}
                if self.numbers && s.thor {
                    if let Some(ok) = self.write_number_slot(at, lhs, rhs, depth+1) {return ok;}
                }
                if n.op=="=" && !lhs.is_empty() && matches!(rhs,[v] if s.node(*v).kind=="SwitchExpr")
                    && lhs.iter().all(|&id|self.local(Ref{node:id,..at}, Local::Big)) {
                    let mut seen=HashSet::new();
                    return lhs.iter().all(|&v|seen.insert(s.text(v))) && self.number_switch(Ref{node:rhs[0],..at},lhs.len(),true,depth+1);
                }
                if n.op=="=" && lhs.len()>1 && matches!(rhs,[v] if s.node(*v).kind=="SwitchExpr")
                    && lhs.iter().all(|&id|s.node(id).kind=="Ident") {
                    return self.result_bindings(Ref{node:rhs[0],..at},lhs,false,depth+1);
                }
                if let ([dst], [value]) = (lhs, rhs) {
                    if self.has_sets {
                        if let Some(ok)=self.set_store(at,Ref{node:*dst,..at},Ref{node:*value,..at},depth+1) {return ok;}
                    }
                    if n.op=="=" && self.closed_link(Ref{node:*dst,..at},Ref{node:*value,..at},depth+1) {return true}
                    if n.op=="=" && self.text_map_slot(Ref{node:*dst,..at},depth+1) {
                        // Never store a borrowed key with dynamic backing.
                        return self.assertion_operand(Ref{node:*value,..at},depth+1);
                    }
                    if let Some(ok) = self.collection_store(Ref {node:*dst,..at}, Ref {node:*value,..at}, &n.op, depth+1) {
                        return ok;
                    }
                }
                if n.op=="=" && self.slice_stores(at,lhs,rhs,depth+1) {return true;}
                if let [v] = rhs {
                    if n.op=="=" && self.is_tuple_default(Ref{node:*v,..at}) {
                        return self.tuple_bindings(Ref{node:*v,..at}, lhs, false, depth + 1);
                    }
                }
                if let ([dest], [value]) = (lhs, rhs) {
                    if n.op == "=" && self.borrowed_field(Ref { node: *dest, ..at }, false, depth + 1) {
                        return self.assertion_operand(Ref { node: *value, ..at }, depth + 1);
                    }
                    if let Some(&Local::PureCallback(sig)) = self.locals.get(s.text(*dest)) {
                        return n.op == "=" && s.node(*dest).kind == "Ident"
                            && self.pure_callback_input(Ref {node:*value, ..at}, sig, &Default::default(), depth + 1);
                    }
                }
                if let ([dest],[value])=(lhs,rhs) {
                    if s.node(*dest).kind=="Index"
                        && s.role(*dest,"expr").is_some_and(|b| self.view(Ref{node:b,..at},true)) {
                        return matches!(n.op.as_str(),"="|"+="|"-="|"*="|"/="|"%="|"&="|"|=")
                            && s.role(*dest,"index").is_some_and(|n|self.expr(Ref{node:n,..at},depth+1))
                            && self.expr(Ref{node:*value,..at},depth+1);
                    }
                }
                if self.raylib && n.op=="=" && !lhs.is_empty() && lhs.len()==rhs.len() && lhs.iter().all(|node|self.pixel_index(Ref{node:*node,..at},depth+1)) {
                    return rhs.iter().all(|node|self.expr(Ref{node:*node,..at},depth+1))
                }
                if self.raylib && n.op=="=" && self.window==Window::Ready {
                    if let ([a,b],[x,y])=(lhs,rhs) {
                        let r=|node|Ref{node,..at};
                        if self.local(r(*a),Local::LiveTarget) && self.local(r(*b),Local::LiveTarget)
                            && self.local(r(*x),Local::LiveTarget) && self.local(r(*y),Local::LiveTarget)
                            && self.r.symbol(r(*a))==self.r.symbol(r(*y)) && self.r.symbol(r(*b))==self.r.symbol(r(*x)) {
                            return true;
                        }
                    }
                }
                if !lhs.is_empty() && lhs.iter().all(|node| self.local(Ref { node: *node, ..at }, Local::Big)) {
                    let mut distinct = HashSet::new();
                    return (n.op == "=" || lhs.len()==1 && matches!(n.op.as_str(),"+="|"-="|"*="|"/="|"%="|"%%="|"&="|"|="|"~="|"<<="|">>="))
                        && lhs.len() == rhs.len()
                        && lhs.iter().all(|id| distinct.insert(s.text(*id)))
                        && rhs
                            .iter()
                            .all(|node| self.big_operand(Ref { node: *node, ..at }, depth + 1));
                }
                if let ([dest],[value])=(lhs,rhs) {
                    if s.node(*dest).kind=="Index" && n.op=="=" {
                        if let Some(base)=s.role(*dest,"expr").map(|node|Ref{node,..at}) {
                            if let Some((ty,unfilled))=self.record_queue(base) {
                                let Some(idx)=s.role(*dest,"index").map(|node|Ref{node,..at}) else {return false;};
                                if self.array_in_range(base) || !self.root_pointer(Ref{node:*value,..at},depth+1) || !self.expr(idx,depth+1) {return false;}
                                if unfilled {
                                    if self.declaration_block(base).is_none_or(|b|Some(b.node)!=s.node(at.node).parent)
                                        || self.shapes.untyped_integer(idx,depth+1)!=Some(0) {return false;}
                                    self.locals.insert(s.text(base.node).to_owned(),Local::RecordQueue(ty,false));
                                }
                                return true;
                            }
                        }
                    }
                }
                if let [dest] = lhs {
                    if self.local(Ref{node:*dest,..at},Local::FormattedText){
                        return n.op=="=" && matches!(rhs,[v] if self.buffer_format(Ref{node:*v,..at},depth+1))
                    }
                    if n.op=="=" && self.plain_maybe(Ref{node:*dest,..at}) && matches!(rhs,[v] if self.r.native_builtin(Ref{node:*v,..at},"nil")) {return true}
                    if self.local(Ref { node: *dest, ..at }, Local::BorrowedCstring) {
                        return n.op == "=" && matches!(rhs,[v] if self.retained_title(Ref {node:*v, ..at}, depth + 1));
                    }
                    if n.op == "="
                        && s.node(*dest).kind == "Index"
                        && s.role(*dest, "expr")
                            .is_some_and(|b| self.local(Ref { node: b, ..at }, Local::TitleBuffer))
                    {
                        return matches!(rhs,[v] if s.node(*v).kind=="Literal" && s.text(*v)=="0")
                            && s.role(*dest, "index")
                                .is_some_and(|n| self.expr(Ref { node: n, ..at }, depth + 1));
                    }
                    if n.op == "="
                        && s.node(*dest).kind == "Index"
                        && s.role(*dest, "expr").is_some_and(|base| {
                            self.bytes(Ref { node: base, ..at }) || self.local(Ref{node:base,..at},Local::FormatBuffer) && matches!(rhs,[v] if s.node(*v).kind=="Literal" && s.text(*v)=="0")
                                || self.owner_element(Ref{node:base,..at},depth+1)
                                || self.local(Ref { node: base, ..at }, Local::ArrayOwner)
                        })
                    {
                        return s
                            .role(*dest, "index")
                            .is_some_and(|idx| self.expr(Ref { node: idx, ..at }, depth + 1))
                            && matches!(rhs,[value] if self.expr(Ref{node:*value,..at},depth+1));
                    }
                }
                if !self.zero_records.is_empty() && n.op=="=" && lhs.len()==1 && rhs.len()==1 {
                    if let Some(ty)=self.record_part(Ref{node:lhs[0],..at},depth+1) {
                        return self.record_store(ty,Ref{node:rhs[0],..at},depth+1);
                    }
                }
                let ok = matches!(n.op.as_str(), "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "<<=" | ">>=" | "~=" | "%%=" | "**=")
                    && lhs.iter().all(|id| {
                        let dest = Ref { node: *id, ..at };
                        if s.text(*id) == "_"
                            || self.place(dest, depth + 1)
                            || n.op == "=" && self.flag_decl(dest).is_some()
                        {
                            return true;
                        }
                        self.note(
                            dest,
                            "Vet cannot establish a live local or borrowed destination for this write.",
                        );
                        false
                    })
                    && self.plain_values(at, rhs, true, depth + 1);
                if ok && n.op == "=" {
                    self.record_flag_assignment(at);
                }
                ok
            }
            "ExpressionStatement" => child("expr").is_some_and(|v| {
                if self.has_sets && s.node(v.node).kind=="Call" {
                    if let Some(ok)=self.set_action(at,v,false,depth+1) {return ok;}
                }
                if s.thor && s.node(v.node).kind=="Call" {
                    if self.thread {if let Some(ok)=self.merge_maps(v,depth+1){return ok;}}
                    if let Some(ok)=self.map_call(v,true,depth+1){return ok;}
                    if let Some(ok)=self.text_list_action(v,at,depth+1){return ok}
                    if let Some(ok)=self.manual_transfer(v,at,depth+1){return ok}
                }
                if self.numbers && s.thor && s.node(v.node).kind=="Call" {
                    if let Some(ok)=self.number_action(at,v,false,depth+1) { return ok; }
                }
                if s.node(v.node).kind=="Call" && s.role(v.node,"callee").is_some_and(|n|
                    s.text(n).ends_with("write_rune") && self.r.library_member(Ref{node:n,..v},"core:strings").as_deref()==Some("write_rune")) {
                    return matches!(s.group(v.node,"args"),[builder,r] if s.node(*builder).kind=="Unary" && s.node(*builder).op=="&"
                        && s.role(*builder,"expr").is_some_and(|b|self.local(Ref{node:b,..v},Local::Builder))
                        && self.expr(Ref{node:*r,..v},depth+1));
                }
                if self.numbers && s.thor && self.number_observer(v,depth+1) {return true;}
                if s.node(v.node).kind == "OrElse" && self.arena_transition(at) { return true; }
                if s.node(v.node).kind == "Call"
                    && s.role(v.node, "callee")
                        .is_some_and(|node| self.r.native_builtin(Ref { node, ..v }, "assert"))
                {
                    let [condition, message @ ..] = s.group(v.node, "args") else {
                        return false;
                    };
                    return (message.is_empty()
                        || matches!(message, [m] if s.node(*m).kind == "Literal" && s.node(*m).op == "string"))
                        && self.predicate(Ref { node: *condition, ..v }, depth + 1);
                }
                // A disabled assertf elides its arguments. Limit this contract
                // to scalar reads, so neither configuration can change ownership.
                if s.node(v.node).kind == "Call"
                    && s.role(v.node, "callee").is_some_and(|c| {
                        s.text(c).rsplit('.').next() == Some("assertf")
                            && self.r.library_member(Ref { node: c, ..v }, "core:fmt").as_deref() == Some("assertf")
                    })
                {
                    let [cond, fmt, args @ ..] = s.group(v.node, "args") else {
                        return false;
                    };
                    let cond = Ref { node: *cond, ..v };
                    return (self.r.native_builtin(cond, "false")
                        || self.r.native_builtin(cond, "true")
                        || self.local(cond, Local::Scalar))
                        && (default_verb_format(s, *fmt, args.len())
                            || default_verb_format(s, *fmt, 0))
                        && args.iter().all(|node| {
                            let arg = Ref { node: *node, ..v };
                            if s.node(*node).kind == "Index"
                                && s.role(*node, "expr").is_some_and(|b| self.local(Ref {node:b, ..at}, Local::TextParts))
                                && s.role(*node, "index").is_some_and(|i| self.assertion_operand(Ref {node:i, ..at}, depth + 1)) {
                                return true;
                            }
                            self.local(arg, Local::Scalar)
                                && self.r.symbol(arg).is_some_and(|id| {
                                    let sym = &self.r.symbols[id];
                                    sym.annotation
                                        .is_some_and(|node| values::number(self.r, Ref { node, ..sym.reference }))
                                })
                        });
                }
                // The default runtime handler can consume a live literal message.
                // Continue checking following code, without deriving reachability
                // or a postcondition from the panic.
                if s.node(v.node).kind == "Call"
                    && s.role(v.node,"callee").is_some_and(|c| self.r.native_builtin(Ref {node:c, ..v}, "panic"))
                    && matches!(s.group(v.node,"args"), [msg] if s.node(*msg).kind == "Literal" && s.node(*msg).op == "string") {
                    self.uses_runtime = true;
                    return true;
                }
                // The reviewed os.exit terminates without running user finalizers.
                // Continue checking the remaining statements conservatively.
                if s.node(v.node).kind == "Call"
                    && s.role(v.node, "callee").is_some_and(|c| {
                        s.text(c).rsplit('.').next() == Some("exit")
                            && self.r.library_member(Ref { node: c, ..v }, "core:os").as_deref() == Some("exit")
                    })
                    && matches!(s.group(v.node,"args"),[code] if self.expr(Ref {node:*code,..v}, depth+1))
                {
                    return true;
                }
                if self.raylib && s.node(v.node).kind == "Call" {
                    if let Some(callee) = s.role(v.node, "callee") {
                        if let Some(ok) = self.format_label(v, Ref { node: callee, ..at }, depth) {
                            return ok;
                        }
                        if let Some(ok) = self.ray_call(v, Ref { node: callee, ..at }, depth, true) {
                            return ok;
                        }
                    }
                }
                if s.node(v.node).kind == "Call"
                    && s.role(v.node, "callee").is_some_and(|node| {
                        s.text(node).rsplit('.').next() == Some("printfln")
                            && self.r.library_member(Ref { node, ..v }, "core:fmt").as_deref() == Some("printfln")
                    })
                {
                    let [fmt, args @ ..] = s.group(v.node, "args") else {
                        return false;
                    };
                    return default_verb_format(s, *fmt, args.len())
                        && args.iter().all(|n| self.text_value(Ref{node:*n,..v},depth+1) || self.expr(Ref { node: *n, ..v }, depth + 1))
                        || s.role(v.node,"callee").is_some_and(|node|self.io_call(v,Ref{node,..v},depth+1));
                }
                if let Some(returns_count) = s
                    .role(v.node, "callee")
                    .filter(|_| s.node(v.node).kind == "Call")
                    .and_then(|node| startup::output(self.r, Ref { node, ..at }))
                {
                    if let [id] = s.group(v.node,"args") {
                        if s.node(*id).kind=="Literal" && s.node(*id).op=="string" {return true;}
                        if self.tuple_call(Ref{node:*id,..at},false,depth+1).is_some() {return true;}
                    }
                    return s.group(v.node, "args").iter().all(|id| {
                        if s.node(*id).kind == "FieldValue" {
                            return s
                                .role(*id, "field")
                                .is_some_and(|n| s.text(n) == "sep" || !returns_count && s.text(n) == "end")
                                && s.role(*id, "value")
                                    .is_some_and(|n| s.node(n).kind == "Literal" && s.node(n).op == "string");
                        }
                        self.consumed_text(Ref { node: *id, ..at }, depth + 1)
                            || self.fresh_owner(Ref{node:*id,..at},depth+1)==Some(Local::OwnedText)
                                && {
                                    // Output borrows its argument. A returned owner used
                                    // directly here has no registered cleanup in this scope.
                                    if let Some(audit) = &mut self.cleanup { audit.blocked = true; }
                                    true
                                }
                            || self.materialized_field(Ref { node: *id, ..at }, false, depth + 1)
                            || self.local(Ref { node: *id, ..at }, Local::ReadError)
                            || self.numbers && s.thor && self.live_number(Ref { node: *id, ..at }, depth + 1)
                                && { self.uses_runtime = true; true }
                            || self.live_flat_slice(Ref { node: *id, ..at }, depth + 1)
                            || self.expr(Ref { node: *id, ..at }, depth + 1)
                    });
                }
                self.expr(v, depth + 1)
            }),
            "Defer" => {
                if self.has_sets {
                    if let Some(ok)=child("stmt").and_then(|v|s.role(v.node,"expr"))
                        .and_then(|node|self.set_action(at,Ref{node,..at},true,depth+1)) {return ok;}
                }
                self.defer_owner(at)
                    || self.defer_map_rows(at,depth+1)
                    || self.numbers && s.thor && self.defer_collection(at, depth+1)
                    || self.defer_materialized(at)
                    || self.deferred_field(at)
                    || self.numbers && s.thor && child("stmt").and_then(|v|s.role(v.node,"expr")).is_some_and(|node|
                        self.number_action(at,Ref{node,..at},true,depth+1)==Some(true))
                    || self.defer_file(at)
                    || self.arena_transition(at)
                    || self.has_nested_arrays && self.nested_cleanup(at,depth+1)
                    || self.array_cleanup(at, depth)
                    || self.raylib && self.deferred_fps(at, depth)
            }
            "Return" if self.active_helper.is_some_and(|(_, entry)| entry != self.window) => {
                self.note(at, "This return would leave the helper's drawing frame open.");
                false
            }
            "Return" => match (s.group(at.node, "values"), self.returns) {
                ([], _) => {
                    matches!(self.returns, Results::None | Results::InspectNumber | Results::Values { named: true, .. })
                        && (self.in_helper || matches!(self.window, Window::Closed | Window::Cold))
                }
                (values, Results::Tuple {count,text}) => self.tuple_values(at,values,count,text,depth+1),
                (values, Results::Values { count, .. }) => {
                    self.plain_values(at, values, count == values.len(), depth + 1)
                }
                ([v],Results::Number) => self.big_operand(Ref{node:*v,..at},depth+1)
                    || s.thor && self.local(Ref{node:*v,..at},Local::BorrowedBig),
                ([v],Results::FreshMap) => self.local(Ref{node:*v,..at},Local::JoinedHead) && !self.deferred.contains(s.text(*v)),
                ([v],Results::FreshSlice) => self.flat_storage(Ref{node:*v,..at},depth+1)==Some(Local::SliceOwner),
                ([v],Results::BufferText) => self.local(Ref{node:*v,..at},Local::FormattedText) || self.static_text(Ref{node:*v,..at},depth+1),
                ([v],Results::OwnedString) => {
                    s.node(*v).kind=="Call" && s.role(*v,"callee").is_some_and(|n|self.r.library_member(Ref{node:n,..at},"core:strings").as_deref()==Some("to_string"))
                        && matches!(s.group(*v,"args"),[n] if self.local(Ref{node:*n,..at},Local::Builder))
                }
                ([ptr], Results::StaticPointer) => s.node(*ptr).kind=="Unary" && s.node(*ptr).op=="&"
                    && s.role(*ptr,"expr").is_some_and(|n|self.local(Ref{node:n,..at},Local::StaticValue)),
                ([data, err], Results::BytesAndError) => {
                    self.local(Ref { node: *data, ..at }, Local::ResultBytes)
                        && (self.local(Ref { node: *err, ..at }, Local::ReadError)
                            || self.r.native_builtin(Ref { node: *err, ..at }, "nil"))
                }
                _ => false,
            },
            _ => false,
        }
    }
}
