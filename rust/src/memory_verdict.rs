//! Fail-closed proof for one checked executable. Lint findings may use
//! hypothetical procedure inputs; only an execution from main supplies a witness.
use crate::{
    ast::{NodeId, Span},
    project::Project,
    semantics::{Ref, Resolver},
    unverified::Mode,
};
use serde::Serialize;
use serde_json::{json, Value as Json};
use std::collections::{HashMap, HashSet};

#[path = "memory_certificate.rs"]
mod certificate;
#[path = "memory_decision.rs"]
mod decision;
#[path = "memory_evidence.rs"]
mod evidence;
#[path = "memory_execution.rs"]
mod execution;
#[path = "memory_ownership.rs"]
mod ownership;
pub(crate) use ownership::claim;
#[path = "memory_scalar.rs"]
mod scalar;
#[path = "memory_partitions.rs"]
pub(crate) mod partitions;
#[path = "memory_startup.rs"]
mod startup;
#[path = "memory_format.rs"]
pub(crate) mod format;
#[path = "memory_values.rs"]
mod values;

pub(crate) struct Report {
    verdict: &'static str,
    entry: std::path::PathBuf,
    target: String,
    flags: Vec<String>,
    trace: Vec<Event>,
    undetermined: Vec<Event>,
    repeated_lints: HashSet<usize>,
    seen_reasons: HashSet<(String, Option<String>, Option<u64>)>,
    leaks: Json,
    cleanup_budget_stops: usize,
    certificate: Option<Box<Json>>,
}

#[derive(Clone, Serialize)]
struct Event {
    pos: Json,
    message: String,
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    context: Option<Box<ProofContext>>,
}

const EXECUTIONS: usize = 32;
const EXECUTION_STEPS: usize = 16_384;

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
enum Limit {
    Executions,
    ExecutionSteps,
    ExecutionDepth,
    StructuralSteps,
    StructuralDepth,
}

impl Limit {
    fn details(self) -> (usize, &'static str) {
        match self {
            Self::Executions => (EXECUTIONS, "Branch budget reached (32 executions). A pending outcome still needs checking. Look for independent allocations or conditions whose outcomes can continue together."),
            Self::ExecutionSteps => (EXECUTION_STEPS, "Execution step budget (16,384) reached. Check whether each iteration can use the same live owners without replacing them."),
            Self::ExecutionDepth => (values::NESTING_LIMIT, "Execution nesting limit (80) reached. Check recursive calls for a change of owner or an unbounded traversal."),
            Self::StructuralSteps => (values::WORK_LIMIT, "The structural proof reached its 4,096-step budget. Isolate the operation with its owner and cleanup to identify the missing invariant."),
            Self::StructuralDepth => (values::NESTING_LIMIT, "The structural proof reached its nesting limit (80). Check nested helpers for a stable borrowing contract."),
        }
    }
}

#[derive(Clone, Serialize)]
struct ProofContext {
    operation: String,
    call_chain: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    argument_state: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<Limit>,
    #[serde(skip_serializing_if = "Option::is_none")]
    maximum: Option<usize>,
}

impl ProofContext {
    fn new(r: &Resolver<'_>, text: &str, calls: &[Ref]) -> Self {
        // Keep excerpts small even when the selected span is a whole loop.
        let mut chars = text.chars();
        let mut operation = String::new();
        for ch in chars.by_ref().take(100) {
            if ch == '\n' || ch == '\r' {
                break;
            }
            operation.push(ch);
        }
        if chars.next().is_some() {
            operation.push('…');
        }
        let call_chain = calls
            .iter()
            .filter_map(|p| {
                let s = &r.sources[p.file];
                let decl = s.node(p.node).parent?;
                s.group(decl, "names").first().map(|name| s.text(*name).to_owned())
            })
            .collect();
        Self {
            operation,
            call_chain,
            argument_state: None,
            limit: None,
            maximum: None,
        }
    }
}

impl Event {
    fn marker(&self, raw: &str, tone: Option<crate::diagnostic::Tone>, color: bool) -> Option<String> {
        use crate::diagnostic::{paint, tabs};
        let start = self.pos["offset"].as_u64()? as usize;
        let end = self.pos["end_offset"].as_u64()? as usize;
        // Bound both scans, including for generated one-line files.
        let left = start.saturating_sub(241);
        let right = raw.len().min(start.saturating_add(241));
        let begin = raw.as_bytes().get(left..start)?.iter()
            .rposition(|b| *b == b'\n').map_or(left, |i| left + i + 1);
        let stop = raw.as_bytes().get(start..right)?.iter()
            .position(|b| matches!(*b, b'\r' | b'\n')).map_or(right, |i| start + i);
        if stop - begin > 240 { return None; }
        let prefix = raw.get(begin..start)?;
        let rest = raw.get(start..stop)?;
        let selected = raw.get(start..end.min(stop))?;
        let indent = tabs(prefix).chars().count();
        let width = tabs(&format!("{prefix}{selected}")).chars().count().saturating_sub(indent).max(1);
        Some(format!("    {}\n    {}{}\n", tabs(&format!("{prefix}{rest}")), " ".repeat(indent),
                     paint(&"^".repeat(width), tone, color)))
    }

    fn limit(r: &Resolver<'_>, at: Ref, kind: Limit, calls: &[Ref], detailed: bool) -> Self {
        let (maximum, message) = kind.details();
        let mut event = Self::at(r, at, message)
            .with_context(r, r.sources[at.file].text(at.node), calls, detailed);
        if let Some(context) = &mut event.context {
            context.limit = Some(kind);
            context.maximum = Some(maximum);
        }
        event
    }
    fn at(r: &Resolver<'_>, at: Ref, message: impl Into<String>) -> Self {
        let s = &r.sources[at.file];
        Self::span(s, s.node(at.node).span, message)
    }
    fn span(s: &crate::ast::Source, span: Span, message: impl Into<String>) -> Self {
        let (line, column) = s.position(span.start);
        let (end_line, end_column) = s.position(span.end);
        Self {
            pos: json!({"file":s.path,"line":line,"column":column,"end_line":end_line,
            "end_column":end_column,"offset":span.start,"end_offset":span.end}),
            message: message.into(),
            context: None,
        }
    }
    fn with_context(mut self, r: &Resolver<'_>, text: &str, calls: &[Ref], detailed: bool) -> Self {
        if detailed {
            self.context = Some(Box::new(ProofContext::new(r, text, calls)));
        }
        self
    }
    fn config(message: impl Into<String>) -> Self {
        Self {
            pos: Json::Null,
            message: message.into(),
            context: None,
        }
    }
}
impl Report {
    pub(crate) fn exit_code(&self) -> i32 {
        if self.verdict == "unsafe" {
            3
        } else {
            0
        }
    }
    fn gap(&mut self, event: Event) {
        let key = (
            event.message.clone(),
            event.pos["file"].as_str().map(str::to_owned),
            event.pos["offset"].as_u64(),
        );
        if self.seen_reasons.insert(key) {
            self.undetermined.push(event);
        }
    }
    fn visible_reasons(&self, mode: Mode) -> &[Event] {
        if mode == Mode::Summary {
            &[]
        } else {
            &self.undetermined
        }
    }
    pub(crate) fn json(&self, mode: Mode) -> Json {
        let mut packet = json!({
            "verdict": self.verdict, "entry": self.entry, "target": self.target, "flags": self.flags,
            "trace": self.trace, "leaks": self.leaks, "cleanup_budget_stops": self.cleanup_budget_stops, "undetermined_count": self.undetermined.len(),
            "undetermined": self.visible_reasons(mode)
        });
        if let Some(candidate) = &self.certificate {
            packet["proof_input"] = (**candidate).clone();
        }
        packet
    }
    pub(crate) fn text(&self, project: &Project) -> String {
        let mode = project.options.unverified;
        let terse = self.flags.iter().any(|f| f == "-terse-errors");
        let unix = self.flags.iter().any(|f| f == "-error-pos-style:unix");
        use crate::diagnostic::{paint, terminal_color, unverified_message, Tone};
        let color = terminal_color();
        let tone = match self.verdict {
            "safe" => Some(Tone::Green), "unsafe" => Some(Tone::Red),
            "undetermined" => Some(Tone::Yellow), _ => None,
        };
        let mut s = format!("Memory safety: {} ({})", paint(self.verdict, tone, color), self.target);
        if self.verdict == "undetermined" && mode == Mode::Summary {
            let n = self.undetermined.len();
            let noun = if n == 1 { "reason" } else { "reasons" };
            s.push_str(&format!(". {n} {noun}. Use --unverified for details."));
        }
        s.push('\n');
        // Render the exact buffer used for analysis (including overlays).
        // Avoid a filesystem read or a scan from the beginning for each event.
        let files: HashMap<_,_> = if terse || self.trace.is_empty() && self.visible_reasons(mode).is_empty() {
            HashMap::new()
        } else {
            project.sources.iter().map(|s| (s.path.as_path(), s.raw.as_str())).collect()
        };
        for (label, tone, events) in [
            ("Trace", None, self.trace.as_slice()),
            ("Undetermined", Some(Tone::Yellow), self.visible_reasons(mode)),
        ] {
            if events.is_empty() { continue; }
            let label = paint(label, tone, color);
            for (index, e) in events.iter().enumerate() {
                // Detailed lint notices were just rendered, with their help
                // and notes. Keep their full records in JSON and the counts.
                if tone.is_some() && self.repeated_lints.contains(&index) { continue; }
                let message = unverified_message(&e.message, color);
                let mut shown = false;
                if let Some(file) = e.pos["file"].as_str() {
                    let (line, column) = (&e.pos["line"], &e.pos["column"]);
                    if unix {
                        s.push_str(&format!("  {label}: {file}:{line}:{column}: {message}\n"));
                    } else {
                        s.push_str(&format!("  {label}: {file}({line}:{column}): {message}\n"));
                    }
                    if let Some(raw) = files.get(std::path::Path::new(file)) {
                        let ink = tone.or(Some(Tone::Red));
                        if let Some(mark) = e.marker(raw, ink, color) {
                            s.push_str(&mark);
                            shown = true;
                        }
                    }
                } else {
                    s.push_str(&format!("  {label}: {message}\n"));
                }
                if let Some(context) = &e.context {
                    if !shown && !terse {
                        s.push_str(&format!("    {}\n", context.operation));
                    }
                    if !context.call_chain.is_empty() {
                        s.push_str(&format!("    Call chain: {}\n", context.call_chain.join(" → ")));
                    }
                    if let Some(state) = &context.argument_state {
                        s.push_str(&format!("    {state}\n"));
                    }
                }
            }
        }
        s
    }
}

fn direct_name(r: &Resolver<'_>, at: Ref) -> bool {
    let s = &r.sources[at.file];
    s.node(at.node).kind == "Ident"
        || s.node(at.node).kind == "Selector"
            && s.role(at.node, "expr").is_some_and(|base| {
                let name = s.text(base);
                s.node(base).kind == "Ident"
                    && !r.namespace_imports(at.file, name).is_empty()
                    && r.lookup(Ref { node: base, ..at }, name).is_none()
            })
}

fn missing_call_effects(r: &Resolver<'_>, target: Ref) -> String {
    let name = r.sources[target.file].text(target.node);
    if let Some(id) = r.symbol(target) {
        let sym = &r.symbols[id];
        let src = &r.sources[sym.reference.file];
        if src
            .ancestors(sym.reference.node)
            .any(|n| src.node(n).kind == "ForeignBlock")
        {
            return format!("Foreign call '{name}': vet needs its access bounds and whether it can write, free or retain caller storage.");
        }
        if sym.parameter || sym.annotation.is_some() && !sym.constant {
            return format!("Call to '{name}': the runtime procedure target and its storage effects are unverified.");
        }
    }
    format!("Call to '{name}': vet lacks a verified target and effect summary covering access, release and retention of storage.")
}

// Only flags whose runtime meaning is covered by this first proof domain.
// Unknown native flags can change entry points, runtime hooks or checking.
fn covered_flag(flag: &str) -> bool {
    matches!(
        flag,
        "-debug"
            | "-disable-assert"
            | "-json-errors"
            | "-strict-style"
            | "-terse-errors"
            | "-ignore-warnings"
            | "-warnings-as-errors"
            | "-show-timings"
            | "-show-more-timings"
            | "-vet"
            | "-file"
    ) || (!flag.starts_with("-define:ODIN_") && flag.starts_with("-define:"))
        || [
            "-o:",
            "-thread-count:",
            "-max-error-count:",
            "-error-pos-style:",
            "-vet-",
            "-out:",
        ]
        .iter()
        .any(|prefix| flag.starts_with(prefix))
}

// Hashes in comments and ordinary literals do not change execution. Keep
// interpolations conservative because the diagnostic tokenizer treats their
// embedded expressions as part of the surrounding string.
fn has_directive(text: &str, names: &[&str]) -> bool {
    directive_span(text, names).is_some()
}

// Use the very tokens that stopped the proof to locate the diagnostic.
fn directive_span(text: &str, names: &[&str]) -> Option<Span> {
    if !text.contains('#') || !names.is_empty() && !names.iter().any(|n| text.contains(n)) {
        return None;
    }
    let tokens = crate::diagnosticcleanup::tokens(text);
    // When looking for specific directives, prefer the actual token over a
    // conservative interpolation fallback elsewhere in the same file.
    let mut interpolation = None;
    let pair = tokens
        .windows(2)
        .find(|pair| {
            if pair[0] == "f" && pair[1].starts_with(['"', '`']) {
                interpolation.get_or_insert([pair[0], pair[1]]);
                return names.is_empty();
            }
            pair[0] == "#" && (names.is_empty() || names.contains(&pair[1]))
        })
        .map(|pair| [pair[0], pair[1]])
        .or(interpolation)?;
    let start = pair[0].as_ptr() as usize - text.as_ptr() as usize;
    let end = pair[1].as_ptr() as usize - text.as_ptr() as usize + pair[1].len();
    Some(Span::new(start, end))
}

// AST comment groups can be direct file children. Skip only bytes the lexer
// actually classified as comments or whitespace, never an unknown declaration.
pub(crate) fn comment_group(s: &crate::ast::Source, node: NodeId) -> bool {
    let span = s.node(node).span;
    let mut cursor = span.start;
    let from = s.comments.partition_point(|c| c.end <= cursor);
    for c in &s.comments[from..] {
        if c.start >= span.end {
            break;
        }
        if c.start > cursor && !s.raw[cursor..c.start].trim().is_empty() {
            return false;
        }
        cursor = c.end.min(span.end);
    }
    cursor > span.start && s.raw[cursor..span.end].trim().is_empty()
}

fn inert_scalar(s: &crate::ast::Source, at: Ref, r: &Resolver<'_>) -> bool {
    let Some(typ) = s.role(at.node, "type") else {
        return false;
    };
    let name = s.text(typ);
    matches!(
        name,
        "int" | "uint" | "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" | "f32" | "f64" | "bool"
    ) && r.native_builtin(Ref { node: typ, ..at }, name)
        && s.group(at.node, "values").iter().all(|v| s.node(*v).kind == "Literal")
}

// A local marked unused still executes its initializer. Only this bare,
// compile-time attribute is transparent to the normal declaration rules.
fn plain_local_attributes(s: &crate::ast::Source, id: NodeId) -> bool {
    s.group(id, "attributes").iter().all(|&a| {
        let elems = s.group(a, "elems");
        s.thor && !elems.is_empty() && elems.iter().all(|&e| match s.node(e).kind.as_str() {
            "Ident" => s.text(e) == "unused",
            "FieldValue" => s.role(e,"field").is_some_and(|key| s.text(key)=="vet_ignore")
                && s.role(e,"value").is_some_and(|v| s.node(v).kind=="Compound"
                    && s.role(v,"type").is_none() && s.group(v,"elems").iter()
                        .all(|&tag| s.node(tag).kind=="ImplicitSelector")),
            _=>false,
        })
    })
}

// Only operations specifically requested by an incomplete memory diagnostic
// need bookkeeping. Never grant coverage by walking an enclosing syntax span.
#[derive(Default)]
struct Coverage {
    ordered_slots: bool,
    local: Option<Box<ContractSites>>,
    audit_cleanup: bool,
    cleanup_complete: bool,
    pending: HashSet<Ref>,
    // Only direct successors of an executed control statement in main.
    // No observations, or any normally continuing edge, gives no credit.
    bypassed: HashMap<Ref, Option<bool>>,
    pending_callbacks: HashSet<Ref>,
    closed_partitions: HashSet<Ref>,
    // None until a normal execution has actually allocated at this site.
    // One unreclaimed instance permanently prevents discharge.
    reclaimed: evidence::Cleanup,
    map_leaks: std::collections::BTreeMap<Ref, MapLeak>,
    unreleased_numbers: std::collections::BTreeSet<Ref>,
    unreleased_maps: std::collections::BTreeSet<Ref>,
}
impl Coverage {
    #[inline]
    fn checked(&mut self, at: Ref) {
        if let Some(local) = &mut self.local { local.checked.insert(at); }
        if !self.pending.is_empty() { self.pending.remove(&at); }
    }
}
// Local lint evidence for check/build (including TLS, which checks libraries
// without an entry point). Never used to award a project verdict. Publish it
// only after validation of all bodies and their callers succeeds. A caller
// can leave unrelated owners to its caller's allocator, unlike a closed proof
// from main. In that case keep all cleanup diagnostics.
#[derive(Default)]
pub(crate) struct ContractSites {
    checked: HashSet<Ref>,
    allocated: HashSet<Ref>,
    incomplete_cleanup: bool,
}

impl ContractSites {
    pub(crate) fn refine(&self, project: &Project, findings: &mut Vec<Json>) {
        if self.checked.is_empty() || findings.is_empty() { return; }
        let r = project.resolver();
        let mut covered = proof_obligations(&r, findings).into_iter().filter(|o| {
            let sites = o.sites.iter().all(|s| self.checked.contains(s));
            let owner = o.kind == decision::Kind::Owner && !self.incomplete_cleanup
                && self.allocated.contains(&o.sites[0]);
            decision::discharge(o.kind, false, sites, owner)
        }).map(|o| o.index).peekable();
        let mut i = 0;
        findings.retain(|_| {
            let hide = covered.next_if_eq(&i).is_some();
            i += 1;
            !hide
        });
    }
}

struct Obligation {
    kind: decision::Kind,
    index: usize,
    // Nonempty. The first entry is the origin except for budget stops,
    // which require all listed procedure roots.
    sites: Vec<Ref>,
}
impl Obligation {
    fn project_proved(&self, coverage: &Coverage, exhaustive: bool) -> bool {
        use decision::Kind;
        let origin = self.sites[0];
        let extra = match self.kind {
            Kind::Lifetime => coverage.closed_partitions.contains(&origin)
                || (exhaustive && self.sites.len() == 1 && coverage.pending.contains(&origin)
                    && coverage.bypassed.get(&origin) == Some(&Some(true))),
            Kind::Owner => coverage.reclaimed.released(origin),
            Kind::Callback => !coverage.pending_callbacks.contains(&origin),
            Kind::Budget => coverage.cleanup_complete,
        };
        let sites = self.sites.iter().all(|s| !coverage.pending.contains(s));
        decision::discharge(self.kind, true, sites, extra)
    }
}
fn proof_obligations(r: &Resolver<'_>, findings: &[Json]) -> Vec<Obligation> {
    if !findings.iter().any(|f| f.get("_proof_sites").is_some()) { return Vec::new(); }
    let files: HashMap<_,_> = r.sources.iter().enumerate().map(|(i,s)| (s.path.as_path(), i)).collect();
    findings.iter().enumerate().filter_map(|(i,f)| {
        if f["certainty"] != "unverified" { return None; }
        let (kind, sites) = evidence::classify(f["code"].as_str()?, f.get("_proof_sites")?)?;
        let refs = sites.iter().map(|site| {
            if site.as_array()?.len() != 5 { return None; }
            let file = *files.get(std::path::Path::new(site[0].as_str()?))?;
            let node = NodeId(usize::try_from(site[1].as_u64()?).ok()?);
            let n = r.sources[file].nodes.get(node.0)?;
            (Some(n.span.start as u64) == site[2].as_u64() && Some(n.span.end as u64) == site[3].as_u64()
                && Some(n.kind.as_str()) == site[4].as_str()).then_some(Ref {file,node})
        }).collect::<Option<Vec<_>>>()?;
        // A checked site cannot retire a diagnostic for another operation.
        // Budget stops are attached to the interrupt, not the listed roots.
        if kind != decision::Kind::Budget {
            let origin = &sites[0];
            let pos = &f["pos"];
            if pos["file"] != origin[0] || pos["offset"] != origin[2]
                || pos["end_offset"] != origin[3] { return None; }
        }
        Some(Obligation { kind, index: i, sites: refs })
    }).collect()
}

#[derive(Clone, Copy)]
enum MapStorage { Table, Row }

struct MapLeak {
    kind: MapStorage,
    store: Ref,
    confirmed: bool,
}

impl Coverage {
    fn map_leak(&mut self, origin: Ref, store: Ref, kind: MapStorage, confirmed: bool) {
        let witness = self.map_leaks.entry(origin).or_insert(MapLeak { kind, store, confirmed });
        if confirmed { witness.confirmed = true; witness.store = store; }
    }
}

// Refine the cleanup finding for this allocation, or add one if table
// insertion failure was the only path the procedure-level pass missed.
fn report_map_leaks(r: &Resolver<'_>, findings: &mut Vec<Json>, rows: std::collections::BTreeMap<Ref, MapLeak>) {
    let existing: HashMap<_, _> = findings.iter().enumerate().filter_map(|(i, f)| {
        matches!(f["code"].as_str(), Some("thor/leak" | "thor/leak-unknown")).then_some((
            (f["pos"]["file"].as_str()?.to_owned(), f["pos"]["offset"].as_u64()?), i))
    }).collect();
    for (origin, MapLeak { kind, store, confirmed }) in rows {
        let src = &r.sources[origin.file];
        let span = src.node(origin.node).span;
        let prior = existing.get(&(src.path.to_string_lossy().into_owned(), span.start as u64)).copied();
        if prior.is_some_and(|i| !confirmed || findings[i]["code"] == "thor/leak") { continue; }
        if !confirmed && crate::vet_attributes::ignored(r, origin.file, span, "leak_unknown") { continue; }
        let message = match (kind, confirmed) {
            (MapStorage::Row, true) => "Definite leak: this heap row is still allocated on a reachable normal exit from main. Replacing or removing a map entry and deleting the table leave its row storage alive.",
            (MapStorage::Row, false) => "Unverified leak: this heap row can remain allocated on a modeled path to normal exit. Keep its owner until map insertion succeeds or release it independently.",
            (MapStorage::Table, true) => "Definite leak: the map allocated table storage and reaches a normal exit from main without releasing it.",
            (MapStorage::Table, false) => "Unverified leak: a modeled path allocates table storage and reaches a normal exit from main without releasing it.",
        };
        let detail = match kind {
            MapStorage::Table => "This insertion first allocated storage for the table.",
            MapStorage::Row => "This map store uses the row.",
        };
        let finding = json!({"type":"warning","stage":"vet","code":if confirmed {"thor/leak"} else {"thor/leak-unknown"},
            "certainty":if confirmed {"definite"} else {"unverified"},"pos":Event::at(r,origin,"").pos,"msgs":[message],
            "related":[{"pos":Event::at(r,store,"").pos,"message":detail}]});
        if let Some(i) = prior { findings[i] = finding; } else { findings.push(finding); }
    }
}

// Only compare two resolved constants of the same logical type.
// Use the compiler's exact comparison, including for rational values.
pub(crate) fn number_condition(r: &Resolver<'_>, at: Ref) -> Option<bool> {
    let s = &r.sources[at.file];
    let n = s.node(at.node);
    if !s.thor
        || n.kind != "Binary"
        || !matches!(n.op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=")
    {
        return None;
    }
    let value = |key| {
        let v = Ref {
            node: s.role(at.node, key)?,
            ..at
        };
        let site = values::constant(r, v)?;
        r.logical_constants.get(&site)
    };
    crate::bigconstantvalue::binary(value("left")?, value("right")?, &n.op).ok()?["value"].as_bool()
}

// Save only small, already evaluated numbers for branch selection. The
// lowering resolver is consumed by emission, sometimes on another thread.
// Never re-run compile-time code or duplicate unbounded digit packets here.
pub(crate) fn numeric_facts(r: &Resolver<'_>) -> std::collections::BTreeMap<Ref, Json> {
    r.logical_constants
        .iter()
        .take(values::WORK_LIMIT)
        .filter_map(|(&at, packet)| {
            let small = |key: &str| packet[key].as_str().is_some_and(|s| s.len() <= 128);
            match packet["kind"].as_str() {
                Some("big_integer") if small("value") => Some((at, packet.clone())),
                Some("big_rational") if small("numerator") && small("denominator") => {
                    Some((at, packet.clone()))
                }
                _ => None,
            }
        })
        .collect()
}

// lb_build_assign_stmt and lb_build_assignment in the reviewed Odin LLVM
// backend collect lvalues, evaluate RHS expressions in order, then store.
// Do not extrapolate this to another backend or a different SDK revision.
fn ordered_slots(version: &[u8]) -> bool {
    const DECEMBER: &str = "0cb00f88951f916d16aa08739f4550b7a975e555";
    const REVIEWED: &str = "8169255b97b85d6a08691d99764f51fb01f92b5a";
    // The private build changes only entity name publication and task
    // accounting. Neither patch edits assignment lowering or SDK sources.
    const BACKPORT: &str = "dev-2026-10:8169255b9+3c6fe188d+c4ce84ed9";
    // Odin prints argv[0], including an absolute path when probed by
    // the frontend. Only the build identifier following it is stable.
    std::str::from_utf8(version).ok()
        .and_then(|v| v.trim().rsplit_once(" version "))
        .is_some_and(|(_, build)| {
            build == BACKPORT || build.split_once(':')
                .is_some_and(|(version, rev)| rev.len() >= 9 && match version {
                    "dev-2026-12" => DECEMBER.starts_with(rev),
                    "dev-2026-10" => REVIEWED.starts_with(rev),
                    _ => false,
                })
        })
}

// A stop is evidence about reachability only on this concrete path.
// Follow syntax edges to a common ordered parent, never just byte offsets.
// Restrict to the single invocation of main. A loop, deferred action or
// separate procedure can have visited a later-looking site earlier.
fn skipped_index(r: &Resolver<'_>, main: Ref, stops: &[Ref], ordered: bool, f: &Json) -> bool {
    let Some(site) = f.get("_proof_sites").and_then(|x| x.get("stale_index")) else { return false };
    if site[0].as_u64() != Some(main.file as u64) || f["code"] != "thor/lifetime" { return false; }
    let Some(id) = site[1].as_u64().and_then(|i| usize::try_from(i).ok()).map(NodeId)
        else { return false };
    let s = &r.sources[main.file];
    let Some(node) = s.nodes.get(id.0) else { return false };
    if node.kind != "Index" || f["pos"]["offset"].as_u64() != Some(node.span.start as u64)
        || f["pos"]["end_offset"].as_u64() != Some(node.span.end as u64) {
        return false;
    }
    let path = |leaf| {
        let mut ids = vec![leaf];
        for parent in s.ancestors(leaf).take(values::NESTING_LIMIT) {
            if parent == main.node { ids.reverse(); return Some(ids); }
            if matches!(s.node(parent).kind.as_str(), "Procedure" | "For" | "Range" | "Defer") {
                return None;
            }
            ids.push(parent);
        }
        None
    };
    let Some(read) = path(id) else { return false };
    !stops.is_empty() && stops.iter().all(|stop| {
        if stop.file != main.file { return false; }
        let Some(trap) = path(stop.node) else { return false };
        let shared = trap.iter().zip(&read).take_while(|(x,y)| x == y).count();
        if shared == 0 || shared >= trap.len().min(read.len()) { return false; }
        let (parent, first, later) = (trap[shared-1], trap[shared], read[shared]);
        match s.node(parent).kind.as_str() {
            "Block" | "Case" => s.node(first).span.end <= s.node(later).span.start,
            "Binary" if matches!(s.node(parent).op.as_str(), "&&" | "||") =>
                s.role(parent, "left") == Some(first) && s.role(parent, "right") == Some(later),
            "Assignment" if ordered && s.node(parent).op == "=" && first == stop.node && later == id => {
                let lhs = s.group(parent, "lhs");
                let rhs = s.group(parent, "rhs");
                lhs.len() > 1 && lhs.len() == rhs.len() && rhs.contains(&later)
                    && (lhs.contains(&first) || rhs.contains(&first)
                        && s.node(first).span.end <= s.node(later).span.start)
            }
            _ => false,
        }
    })
}

pub(crate) fn analyze(project: &Project, findings: &mut Vec<Json>) -> Report {
    let _phase = crate::profile::span("vet.memory_verdict");
    let mut r = project.resolver();
    // Reuse the compiler's exact integer substitutions when resolving
    // compile-time selections. Never copy large aggregate packets into vet.
    if !project.evaluated.is_empty() && r.evaluated.is_empty() {
        let mut known = std::collections::BTreeMap::new();
        for (&site, packet) in project.evaluated.iter().take(values::WORK_LIMIT) {
            if packet["kind"]=="integer" && packet["value"].as_str().is_some_and(|n| n.len()<=40) {
                known.insert(site,packet.clone());
            }
        }
        r.set_evaluations(known);
    }
    for (&at,packet) in &project.vet_constants {
        r.remember_logical_constant(at,packet.clone());
    }
    let folded = values::folded_scalars(project, &mut r);
    let target = project
        .frontend
        .target
        .as_ref()
        .map(|(a, b)| format!("{a}-{b}"))
        .unwrap_or_else(|| format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH));
    let count = |code: &str| findings.iter().filter(|f| f["code"] == code).count();
    let mut report = Report {
        verdict: "undetermined",
        entry: project.options.entry.clone(),
        target,
        flags: project.options.flags.clone(),
        trace: vec![],
        undetermined: vec![],
        seen_reasons: HashSet::new(),
        repeated_lints: HashSet::new(),
        certificate: None,
        cleanup_budget_stops: count("thor/cleanup-incomplete"),
        leaks: json!({"definite":count("thor/leak"),"unverified":count("thor/leak-unknown")}),
    };
    if project.options.odin_compatible {
        report.flags.push("--odin-compatible".to_owned());
    }
    if project.frontend.test {
        report.gap(Event::config("The native test runner chooses entry points and can run tests concurrently. Its scheduling and shared storage are outside the single-threaded proof."));
    }
    for flag in &project.options.flags {
        if !covered_flag(flag) {
            let reason = match flag.as_str() {
                "-no-bounds-check" => "dynamic indices can access storage without a checked bounds trap",
                "-no-entry-point" => "there is no closed executable entry point",
                "-build-mode:test" => continue,
                _ => "its effects on the entry point, runtime or checked accesses are outside the proof",
            };
            report.gap(Event::config(format!("{flag}: {reason}.")));
        }
    }
    let entry_root = if project.options.entry.is_file() {
        project.options.entry.parent()
    } else {
        Some(project.options.entry.as_path())
    };
    let mut startup = startup::Startup::default();
    let mut main = Vec::new();
    let mut procedures = HashMap::new();
    let mut literal_aggregates = HashSet::new();
    let mut packages = entry_root.into_iter().map(|p| p.to_path_buf()).collect::<Vec<_>>();
    let mut files_by_package = HashMap::<_, Vec<_>>::new();
    let mut static_slices = HashSet::new();
    for (file, source) in project.sources.iter().enumerate() {
        if !source.excluded && !source.shared_native {
            if source.thor && source.nodes.iter().any(|n| n.immutable) {
                let sites = crate::lower::Lower::static_slice_values(file, &mut r);
                static_slices.extend(sites.into_iter().map(|node| Ref { file, node }));
            }
            if let Some(directory) = source.path.parent() {
                files_by_package.entry(directory).or_default().push(file);
            }
        }
    }
    let mut visited = HashSet::new();
    let mut shapes = values::Shapes::new(&r, &folded);
    while let Some(package) = packages.pop() {
        if !visited.insert(package.clone()) {
            continue;
        }
        for &file in files_by_package.get(package.as_path()).into_iter().flatten() {
            let source = &project.sources[file];
            // Only a fast negative filter. All positive matches still need
            // declaration identity and a checked numeric expression.
            startup.numbers |= source.thor && (source.raw.contains("Integer")
                || source.raw.contains("Rational") || source.raw.contains("thor:big"));
            let root = Ref { file, node: NodeId(0) };
            if let Some(span) = directive_span(&source.raw, &["no_bounds_check", "no_type_assert"]) {
                let message = if source.raw[span.start..].starts_with('#') {
                    "A local unchecked directive requires an independent access proof."
                } else {
                    "Vet could not rule out unchecked accesses inside interpolations in this file."
                };
                report.gap(Event::span(source, span, message));
            }
            for &node in source.node(root.node).children.iter() {
                let at = Ref { node, ..root };
                match source.node(node).kind.as_str() {
                    "Import" => {
                        let import = source.node(node).op.trim_matches('"');
                        if !import.contains(':') {
                            if let Ok(dependency) = crate::project::canonicalize(package.join(import)) {
                                if files_by_package.contains_key(dependency.as_path()) {
                                    packages.push(dependency);
                                    continue;
                                }
                            }
                        }
                        if source.group(node, "attributes").is_empty() && startup.imported(&r, at, import) {
                            continue;
                        }
                        let reason = if import == "core:thread" {
                            "the package can start workers; worker entry points, shared storage and synchronization are outside the single-threaded model"
                        } else {
                            "package initialization and any registered callbacks must be verified before entry"
                        };
                        report.gap(Event::at(&r, at, format!("Import '{import}': {reason}.")));
                    }
                    "Declaration" => {
                        let names = source.group(node, "names");
                        if names.iter().any(|name| matches!(source.text(*name), "int" | "bool")) {
                            report.gap(Event::at(
                                &r,
                                at,
                                "A package declaration shadows a built-in scalar type used by the memory model.",
                            ));
                        }
                        let values = source.group(node, "values");
                        // A mutable procedure variable can be initialized from a closure.
                        if names.len() == 1
                            && values.len() == 1
                            && !source.node(node).mutable
                            && !source.node(node).immutable
                            && source.node(values[0]).kind == "Procedure"
                        {
                            let proc = Ref { node: values[0], ..at };
                            procedures.insert(at, proc);
                            if Some(package.as_path()) == entry_root && source.text(names[0]) == "main" {
                                main.push(proc);
                            }
                            if !source.group(node, "attributes").is_empty() {
                                let attrs = source.group(node, "attributes");
                                let mut items = attrs
                                    .iter()
                                    .flat_map(|attr| source.group(*attr, "elems"))
                                    .map(|item| source.role(*item, "field").unwrap_or(*item))
                                    .peekable();
                                let unsupported = if items.peek().is_none() {
                                    attrs.first().copied()
                                } else {
                                    // no_alloc is a compile-time obligation, never
                                    // an exemption from checking the procedure.
                                    items.find(|item| !matches!(source.text(*item), "private" | "vet_ignore" | "test" | "unused")
                                        && !(source.thor && matches!(source.text(*item), "no_alloc" | "contract")))
                                };
                                if let Some(item) = unsupported {
                                    report.gap(Event::at(&r, Ref { node: item, ..at }, format!(
                                        "Procedure attribute '{}': its effects on registration and invocation are outside the startup proof.", source.text(item))));
                                }
                            }
                        } else {
                            let inert_constant = matches!(values, [value] if
                                !source.node(node).mutable && !source.node(node).immutable
                                && (matches!(source.node(*value).kind.as_str(), "Literal" | "StructType" | "EnumType" | "ProcedureType" | "MapType")
                                    || source.thor && source.role(node, "type").is_none()
                                        && crate::resulttypes::is_query(&r, Ref{node:*value,..at})
                                    || source.node(*value).kind == "HelperType" && source.role(*value,"expr")
                                        .is_some_and(|ty| source.node(ty).kind == "ProcedureType")
                                    || source.node(*value).kind=="ArrayType" && values::slice_rows(&r, Ref{node:*value,..at}).is_some()));
                            // Visibility on a type or overload set does not install
                            // a hook. Each procedure is still checked independently
                            // at startup and a call needs a resolved body.
                            let group = matches!(values, [v] if names.len()==1 && !source.node(node).mutable
                                && !source.node(node).immutable && source.role(node, "type").is_none()
                                && source.node(*v).kind == "ProcedureGroup" && !source.node(*v).children.is_empty()
                                && source.node(*v).children.iter().all(|&member| {
                                    source.node(member).kind == "Ident"
                                        && r.symbol(Ref { node: member, ..at }).is_some_and(|id| {
                                            let sym = &r.symbols[id];
                                            sym.constant && !sym.immutable && sym.value.is_some_and(|id|
                                                r.sources[sym.reference.file].node(id).kind == "Procedure")
                                        })
                                }));
                            let private_type = group || matches!(values, [v] if inert_constant
                                && matches!(source.node(*v).kind.as_str(), "StructType" | "EnumType" | "ProcedureType" | "MapType"));
                            let problem = if let Some(attr) = source.group(node, "attributes").iter().find(|&&attr| {
                                let items = source.group(attr, "elems");
                                !private_type || items.is_empty() || items.iter().any(|&id| {
                                    if source.thor && source.text(id) == "unused" { return false; }
                                    // A checked callback type declares no executable initializer.
                                    if source.thor && matches!(values, [v] if source.node(*v).kind == "ProcedureType")
                                        && claim::elements(source, attr).contains(&id) { return false; }
                                    source.text(source.role(id, "field").unwrap_or(id)) != "private"
                                        || source.role(id, "value").is_some_and(|v|
                                            !matches!(source.text(v), "\"package\"" | "\"file\""))
                                })
                            }) {
                                *attr
                            } else if startup.numbers && !source.node(node).mutable && !source.node(node).immutable && names.len()==1
                                && source.thor && source.role(node,"type").is_none()
                                && matches!(values,[v] if matches!(source.node(*v).kind.as_str(),"Call"|"Run"|"Binary"|"Ident"|"Unary"|"Paren")
                                    && shapes.constant_number(Ref{node:*v,..at},0)==Some(true)) {
                                startup.runtime(at);
                                continue;
                            } else if group || inert_constant || inert_scalar(source, at, &r) {
                                continue;
                            } else if let Err(site) = shapes.declaration(at) {
                                // A constant alias of a record type has no runtime initializer.
                                // Its layout and defaults are checked when storage is created.
                                if let [value] = values {
                                    if !source.node(node).mutable && !source.node(node).immutable
                                        && source.role(node, "type").is_none()
                                        && source.node(*value).kind == "Ident"
                                        && values::record_type(&r, Ref { node: *value, ..at }, 0,
                                            |t, d| shapes.step(t, d).then_some(()).ok_or(()))
                                            .is_ok_and(|ty| ty.is_some()) {
                                        continue;
                                    }
                                }
                                site
                            } else {
                                if (!source.node(node).mutable || source.node(node).immutable)
                                    && shapes.literal_aggregate(at)
                                {
                                    literal_aggregates.insert(at);
                                }
                                continue;
                            };
                            report.gap(Event::at(
                                &r,
                                Ref { node: problem, ..at },
                                format!(
                                    "Package declaration '{}': initialization, storage and implicit calls have not been verified.",
                                    names.first().map(|id| source.text(*id)).unwrap_or("?")
                                ),
                            ));
                        }
                    }
                    "ExpressionStatement"
                        if source.role(node, "expr").is_some_and(|call| {
                            source.node(call).kind == "Call"
                                && source.role(call, "callee").is_some_and(|c| {
                                    source.node(c).kind == "Directive"
                                        && source.names.get(source.node(c).name) == "assert"
                                })
                                && matches!(source.group(call,"args"),[arg] if !has_directive(source.text(*arg),&[]))
                        }) => {}
                    "Other" if comment_group(source, node) => {}
                    kind => report.gap(Event::at(
                        &r,
                        at,
                        format!("Package-level {kind} may change initialization or register another entry point."),
                    )),
                }
            }
        }
    }
    let obligations = proof_obligations(&r, findings);
    let ordered = project.frontend.toolchain_probe.as_ref().is_some_and(|p| ordered_slots(&p.version));
    let fresh_coverage = || Coverage {
        ordered_slots: ordered,
        local: None,
        audit_cleanup: obligations.iter().any(|o| o.kind == decision::Kind::Budget),
        cleanup_complete:false,
        bypassed: HashMap::new(),
        closed_partitions: HashSet::new(),
        pending_callbacks: obligations.iter().filter(|o| o.kind == decision::Kind::Callback)
            .map(|o| o.sites[0]).collect(),
        map_leaks: Default::default(),
        unreleased_numbers: Default::default(),
        unreleased_maps: Default::default(),
        pending: obligations.iter().flat_map(|o| o.sites.iter().copied()).collect(),
        reclaimed: evidence::Cleanup::track(obligations.iter().filter(|o| o.kind == decision::Kind::Owner)
            .map(|o| o.sites[0])),
    };
    let mut coverage = fresh_coverage();
    let mut stops = findings.iter().any(|f| f.get("_proof_sites")
        .is_some_and(|v| v.get("stale_index").is_some())).then(Vec::new);
    let closed_start = main.len() == 1 && report.undetermined.is_empty();
    let mut complete = false;
    let mut alternative = false;
    if main.len() != 1 {
        report.gap(Event::config(
            "Could not identify one unconditional main procedure in the checked entry package.",
        ));
    } else {
        let detailed = project.options.unverified != Mode::Summary;
        let mut pending = vec![(Vec::new(), (main[0], Vec::new()))];
        let mut address_names=execution::AddressNames::new();
        let mut runs = 0;
        // A bounded path search and an invariant proof are alternatives.
        // Never combine successful prefixes with a partial proof. Start the
        // invariant proof from main with fresh obligations and run it once.
        let mut scalar_checked = false;
        let structural = |startup: &mut startup::Startup, extra: &mut Option<Event>| {
            let mut alternative = fresh_coverage();
            scalar::main(&r, main[0], &procedures, &folded, project.fn_safety_proofs.as_ref(),
                startup, extra, detailed, &mut alternative, &fresh_coverage).then_some(alternative)
        };
        while let Some((path, (origin, calls))) = pending.pop() {
            runs += 1;
            if runs > EXECUTIONS {
                let mut extra = None;
                if report.undetermined.is_empty() && !scalar_checked {
                    if let Some(proved) = structural(&mut startup, &mut extra) {
                        coverage = proved;
                        alternative = true;
                        break;
                    }
                }
                report.gap(Event::limit(&r, origin, Limit::Executions, &calls, detailed));
                if let Some(event) = extra { report.gap(event); }
                break;
            }
            let mut execution = execution::Execution::new(
                &r,
                &procedures,
                &literal_aggregates,
                &static_slices,
                &folded,
                project.fn_safety_proofs.as_ref(),
                &project.options,
                path.clone(),
                detailed,
                &mut coverage,
                &mut address_names,
            );
            let outcome=execution.main(main[0]);
            if execution.uses_runtime {startup.runtime(main[0]);}
            match outcome {
                Ok(()) => { stops = None; execution.finish_arena_allocations(); }
                Err(execution::Stop::Trap(Some(at))) => {
                    if let Some(stops) = &mut stops {
                        if !stops.contains(&at) { stops.push(at); }
                    }
                }
                Err(execution::Stop::Trap(None)) => stops = None,
                Err(execution::Stop::Branch(site)) => {
                    let mut yes = path.clone();
                    yes.push(true);

                    let mut no = path;
                    no.push(false);
                    let calls = if detailed { execution.calls } else { Vec::new() };
                    pending.push((no, (site, calls.clone())));
                    pending.push((yes, (site, calls)));
                }
                Err(execution::Stop::Violation(point)) if closed_start && execution.feasibility_gap.is_none() => {
                    report.trace = execution.take_trace();
                    report.trace.push(point);
                    break;
                }
                Err(execution::Stop::Violation(point)) => {
                    if let Some(reason) = execution.feasibility_gap {
                        report.gap(reason);
                    }
                    report.gap(Event {
                        message: format!("{} Reachability from program startup is unproved.", point.message),
                        ..point
                    });
                }
                Err(execution::Stop::Gap(point)) => {
                    if closed_start && !scalar_checked {
                        scalar_checked = true;
                        let mut extra = None;
                        // The concrete attempt was inconclusive. Only credit
                        // the independent proof that actually establishes safety.
                        if let Some(proved) = structural(&mut startup, &mut extra) {
                            coverage = proved;
                            alternative = true;
                            break;
                        }
                        if let Some(event) = extra {
                            report.gap(event);
                            report.gap(Event {
                                message: format!("The separate path simulation stopped here. {}", point.message),
                                ..point
                            });
                            continue;
                        }
                    }
                    report.gap(point);
                }
            }
        }
        // A stopped search is not exhaustion, even at the last queued path.
        complete = !alternative && pending.is_empty() && report.trace.is_empty()
            && report.undetermined.is_empty();
        alternative &= report.undetermined.is_empty();
        // A concrete run may never enter a conditional transfer's failure
        // arm. Only replace its coverage with a complete independent proof
        // that checks both arms. Do not combine partial proofs or retry a
        // spent structural budget. This cannot change the safety verdict.
        if complete && closed_start && !scalar_checked
            && (!coverage.pending.is_empty() || !coverage.pending_callbacks.is_empty()
                || coverage.reclaimed.unseen().next().is_some())
            && claim::present(r.sources)
        {
            let mut all_arms = fresh_coverage();
            let mut shapes = values::Shapes::new(&r, &folded);
            if ownership::verify(
                &r, main[0], &procedures, &mut shapes, &mut all_arms, &mut None,
                startup.shared, project.fn_safety_proofs.as_ref(),
            )
                && all_arms.pending.is_subset(&coverage.pending)
                && all_arms.pending_callbacks.is_subset(&coverage.pending_callbacks)
                && all_arms.reclaimed.preserves(&coverage.reclaimed)
            {
                coverage = all_arms;
            }
        }
    }
    let witness = !report.trace.is_empty();
    let ready = closed_start && (witness || complete || alternative);
    let verified = startup.finish(project, &r, &mut report, ready);
    report.verdict = decision::verdict(closed_start && verified, witness, complete, alternative);
    if project.options.json && main.len() == 1 && std::env::var_os("THOR_VET_PROOF").as_deref() == Some(std::ffi::OsStr::new("1")) {
        report.certificate = certificate::emit(
            &r, main[0], [closed_start && verified, witness, complete, alternative],
            project.fn_safety_proofs.as_ref(),
        ).map(Box::new);
    }
    if report.verdict == "safe" && !obligations.is_empty() {
        let mut covered = obligations.iter().filter(|o| o.project_proved(&coverage, complete))
            .map(|o| o.index).peekable();
        let mut index = 0;
        findings.retain(|_| {
            let hide = covered.next_if_eq(&index).is_some();
            index += 1;
            !hide
        });
        report.cleanup_budget_stops = findings.iter().filter(|f| f["code"]=="thor/cleanup-incomplete").count();
        report.leaks["unverified"] = json!(findings.iter().filter(|f| f["code"] == "thor/leak-unknown").count());
    }
    if complete && report.verdict == "safe" {
        if let Some(traps) = stops {
            findings.retain(|f| !skipped_index(&r, main[0], &traps, ordered, f));
        }
    }
    if report.verdict == "safe" && (!coverage.unreleased_numbers.is_empty() || !coverage.unreleased_maps.is_empty()) {
        let existing: HashSet<_> = findings.iter().filter_map(|f| {
            if !matches!(f["code"].as_str(), Some("thor/leak" | "thor/leak-unknown")) {
                return None;
            }
            Some((f["pos"]["file"].as_str()?.to_owned(), f["pos"]["offset"].as_u64()?))
        }).collect();
        let numbers = coverage.unreleased_numbers.into_iter().map(|site| (site,
            "Unverified leak: this numeric element or reduction result owns independent storage. Vet could not establish cleanup on every normal exit."));
        let maps = coverage.unreleased_maps.into_iter().map(|site| (site,
            "Unverified leak: this call transfers a worker result map to the caller. Vet could not verify that the caller deletes the map on every normal exit."));
        for (site, message) in numbers.chain(maps) {
            let s = &r.sources[site.file];
            let span = s.node(site.node).span;
            if existing.contains(&(s.path.to_string_lossy().into_owned(), span.start as u64))
                || crate::vet_attributes::ignored(&r, site.file, span, "leak_unknown") {
                continue;
            }
            findings.push(json!({"type":"warning", "stage":"vet", "code":"thor/leak-unknown", "certainty":"unverified",
                "pos":Event::at(&r,site,"").pos,
                "msgs":[message]}));
        }
        report.leaks["unverified"] = json!(findings.iter().filter(|f| f["code"] == "thor/leak-unknown").count());
    }
    if report.verdict == "safe" && !coverage.map_leaks.is_empty() {
        report_map_leaks(&r, findings, coverage.map_leaks);
        report.leaks = json!({
            "definite": findings.iter().filter(|f| f["code"] == "thor/leak").count(),
            "unverified": findings.iter().filter(|f| f["code"] == "thor/leak-unknown").count()
        });
    }
    if report.verdict == "undetermined" {
        for f in findings
            .iter()
            .filter(|f| matches!(f["code"].as_str(), Some("thor/lifetime" | "thor/lifetime-unknown")))
        {
            if let Some(msg) = f["msgs"][0].as_str() {
                let index = report.undetermined.len();
                report.gap(Event {
                    pos: f["pos"].clone(),
                    context: None,
                    message: if f["certainty"] == "definite" {
                        format!("Procedure-level finding; a feasible path from main is still required. {msg}")
                    } else {
                        msg.to_owned()
                    },
                });
                if index < report.undetermined.len() && crate::unverified::is_unverified(f) {
                    report.repeated_lints.insert(index);
                }
            }
        }
    }
    // Startup obligations and procedure-level lint findings need a source
    // excerpt too, but they have no demonstrated call path from main.
    if project.options.unverified != Mode::Summary && !report.undetermined.is_empty() {
        let sources: HashMap<_, _> = r.sources.iter().map(|s| (s.path.as_path(), s)).collect();
        for event in &mut report.undetermined {
            if event.context.is_some() {
                continue;
            }
            let Some(file) = event.pos["file"].as_str() else {
                continue;
            };
            let Some(src) = sources.get(std::path::Path::new(file)) else {
                continue;
            };
            let (Some(start), Some(end)) = (event.pos["offset"].as_u64(), event.pos["end_offset"].as_u64()) else {
                continue;
            };
            if let Some(text) = src.raw.get(start as usize..end as usize) {
                event.context = Some(Box::new(ProofContext::new(&r, text, &[])));
            }
        }
    }
    report
}

#[cfg(test)]
mod decision_tests {
    use super::decision;
    #[test]
    fn unknown_backends_do_not_inherit_operand_order() {
        for (version, expected) in [
            ("odin version dev-2026-12:0cb00f889\n", true),
            ("odin version dev-2026-12:0cb00f88951f916d16aa08739f4550b7a975e555", true),
            ("odin version dev-2026-12:0cb00f889-local", false),
            ("odin version dev-2026-12:0cb00f88", false),
            ("odin version dev-2026-10:0cb00f889", false),
            ("odin version dev-2026-12:8169255b9", false),
            ("odin version dev-2026-10:8169255b9\n", true),
            ("/Applications/Odin SDK/odin version dev-2026-10:8169255b9\n", true),
            ("odin version dev-2026-10:8169255b97b85d6a08691d99764f51fb01f92b5a", true),
            ("odin version dev-2026-10:8169255b9+3c6fe188d+c4ce84ed9", true),
            ("odin version dev-2026-10:8169255b9+3c6fe188d", false),
            ("odin version dev-2026-10:8169255b9+3c6fe188d+c4ce84ed9-local", false),
            ("odin version dev-2026-10:8169255b90", false),
            ("another tool:8169255b9", false),
            ("odin version dev-2026-10:8169255b9-modified", false),
            ("odin version dev-2026-10:8169255", false),
            ("odin version dev-2026-10:123456789", false),
            ("", false),
        ] {
            let recognized = super::ordered_slots(version.as_bytes());
            assert_eq!(recognized, expected);
        }
    }
    #[test]
    fn every_evidence_combination() {
        for mask in 0..16 {
            let [start, witness, complete, alternative] =
                [1,2,4,8].map(|bit| mask & bit != 0);
            let verdict = decision::verdict(start, witness, complete, alternative);
            assert_eq!(verdict == "unsafe", start && witness);
            assert_eq!(verdict == "safe", start && !witness && (complete || alternative));
            assert_eq!(verdict == "undetermined", !start || !(witness || complete || alternative));
        }
    }
}
