//! Fail-closed proof for one checked executable. Lint findings may use
//! hypothetical procedure inputs; only an execution from main supplies a witness.
use crate::{
    ast::NodeId,
    project::Project,
    semantics::{Ref, Resolver},
    unverified::Mode,
};
use serde::Serialize;
use serde_json::{json, Value as Json};
use std::collections::{HashMap, HashSet};

#[path = "memory_execution.rs"]
mod execution;
#[path = "memory_scalar.rs"]
mod scalar;
#[path = "memory_startup.rs"]
mod startup;

pub(crate) struct Report {
    verdict: &'static str,
    entry: std::path::PathBuf,
    target: String,
    flags: Vec<String>,
    trace: Vec<Event>,
    undetermined: Vec<Event>,
    seen_reasons: HashSet<(String, Option<String>, Option<u64>)>,
    leaks: Json,
}

#[derive(Clone, Serialize)]
struct Event {
    pos: Json,
    message: String,
}

impl Event {
    fn at(r: &Resolver<'_>, at: Ref, message: impl Into<String>) -> Self {
        let s = &r.sources[at.file];
        let span = s.node(at.node).span;
        let (line, column) = s.position(span.start);
        let (end_line, end_column) = s.position(span.end);
        Self {
            pos: json!({"file":s.path,"line":line,"column":column,"end_line":end_line,
            "end_column":end_column,"offset":span.start,"end_offset":span.end}),
            message: message.into(),
        }
    }
    fn config(message: impl Into<String>) -> Self {
        Self {
            pos: Json::Null,
            message: message.into(),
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
        json!({
            "verdict": self.verdict, "entry": self.entry, "target": self.target, "flags": self.flags,
            "trace": self.trace, "leaks": self.leaks, "undetermined_count": self.undetermined.len(),
            "undetermined": self.visible_reasons(mode)
        })
    }
    pub(crate) fn text(&self, mode: Mode) -> String {
        let mut s = format!("Memory safety: {} ({})", self.verdict, self.target);
        if self.verdict == "undetermined" && mode == Mode::Summary {
            let n = self.undetermined.len();
            let noun = if n == 1 { "reason" } else { "reasons" };
            s.push_str(&format!(". {n} {noun}. Use --unverified for details."));
        }
        s.push('\n');
        for (label, events) in [
            ("Trace", self.trace.as_slice()),
            ("Undetermined", self.visible_reasons(mode)),
        ] {
            for e in events {
                if let Some(file) = e.pos["file"].as_str() {
                    s.push_str(&format!(
                        "  {label}: {file}({}:{}): {}\n",
                        e.pos["line"], e.pos["column"], e.message
                    ));
                } else {
                    s.push_str(&format!("  {label}: {}\n", e.message));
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
    if !text.contains('#') || !names.is_empty() && !names.iter().any(|n| text.contains(n)) {
        return false;
    }
    let tokens = crate::diagnosticcleanup::tokens(text);
    tokens.windows(2).any(|pair| {
        pair[0] == "#" && (names.is_empty() || names.contains(&pair[1]))
            || pair[0] == "f" && pair[1].starts_with(['"', '`'])
    })
}

// AST comment groups can be direct file children. Skip only bytes the lexer
// actually classified as comments or whitespace, never an unknown declaration.
fn comment_group(s: &crate::ast::Source, node: NodeId) -> bool {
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

pub(crate) fn analyze(project: &Project, findings: &[Json]) -> Report {
    let _phase = crate::profile::span("vet.memory_verdict");
    let r = project.resolver();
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
        leaks: json!({"definite":count("thor/leak"),"unverified":count("thor/leak-unknown")}),
    };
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
    let mut packages = entry_root.into_iter().map(|p| p.to_path_buf()).collect::<Vec<_>>();
    let mut files_by_package = HashMap::<_, Vec<_>>::new();
    for (file, source) in project.sources.iter().enumerate() {
        if !source.excluded && !source.shared_native {
            if let Some(directory) = source.path.parent() {
                files_by_package.entry(directory).or_default().push(file);
            }
        }
    }
    let mut visited = HashSet::new();
    while let Some(package) = packages.pop() {
        if !visited.insert(package.clone()) {
            continue;
        }
        for &file in files_by_package.get(package.as_path()).into_iter().flatten() {
            let source = &project.sources[file];
            let root = Ref { file, node: NodeId(0) };
            if has_directive(&source.raw, &["no_bounds_check", "no_type_assert"]) {
                report.gap(Event::at(
                    &r,
                    root,
                    "A local unchecked directive requires an independent access proof.",
                ));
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
                                let attrs = r.attributes(at);
                                if attrs.is_empty()
                                    || attrs
                                        .iter()
                                        .any(|(name, _)| !matches!(name.as_str(), "private" | "vet_ignore" | "test"))
                                {
                                    report.gap(Event::at(&r,at,"Procedure attributes may register entry, exit, export or deferred hooks. Their invocation is outside this proof."));
                                }
                            }
                        } else if source.group(node, "attributes").is_empty() && inert_scalar(source, at, &r) {
                            // A native-checked literal or zero initializes plain storage.
                            // A later access still needs its own alias and value proof.
                        } else if !source.group(node, "attributes").is_empty()
                            || values.len() != 1
                            || source.node(node).mutable
                            || source.node(node).immutable
                            || !matches!(
                                source.node(values[0]).kind.as_str(),
                                "Literal" | "StructType" | "EnumType"
                            )
                        {
                            report.gap(Event::at(
                                &r,
                                at,
                                format!(
                                    "Package declaration '{}': initialization, storage and implicit calls have not been verified.",
                                    names.first().map(|id| source.text(*id)).unwrap_or("?")
                                ),
                            ));
                        }
                    }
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
    if main.len() != 1 {
        report.gap(Event::config(
            "Could not identify one unconditional main procedure in the checked entry package.",
        ));
    } else {
        let closed_start = report.undetermined.is_empty();
        let mut pending = vec![Vec::new()];
        let mut runs = 0;
        let mut scalar_checked = false;
        while let Some(path) = pending.pop() {
            runs += 1;
            if runs > 32 {
                report.gap(Event::at(
                    &r,
                    main[0],
                    "Branch budget reached; some allocation or condition outcomes remain unverified.",
                ));
                break;
            }
            let mut execution = execution::Execution::new(&r, &procedures, &project.options.flags, path.clone());
            match execution.main(main[0]) {
                Ok(()) | Err(execution::Stop::Trap) => {}
                Err(execution::Stop::Branch) => {
                    let mut yes = path.clone();
                    yes.push(true);

                    let mut no = path;
                    no.push(false);
                    pending.push(no);
                    pending.push(yes);
                }
                Err(execution::Stop::Violation(point)) if closed_start && execution.feasibility_gap.is_none() => {
                    report.verdict = "unsafe";
                    report.trace = execution.trace;
                    report.trace.push(point);
                    break;
                }
                Err(execution::Stop::Violation(point)) => {
                    if let Some(reason) = execution.feasibility_gap {
                        report.gap(reason);
                    }
                    report.gap(Event {
                        pos: point.pos,
                        message: format!("{} Reachability from program startup is unproved.", point.message),
                    });
                }
                Err(execution::Stop::Gap(point)) => {
                    if closed_start && !scalar_checked {
                        scalar_checked = true;
                        if scalar::main(&r, main[0], &procedures) {
                            break;
                        }
                    }
                    report.gap(point);
                }
            }
        }
        if report.verdict != "unsafe" && report.undetermined.is_empty() {
            report.verdict = "safe";
        }
    }
    startup.finish(project, &r, &mut report);
    if report.verdict == "undetermined" {
        for f in findings
            .iter()
            .filter(|f| matches!(f["code"].as_str(), Some("thor/lifetime" | "thor/lifetime-unknown")))
        {
            if let Some(msg) = f["msgs"][0].as_str() {
                report.gap(Event {
                    pos: f["pos"].clone(),
                    message: if f["certainty"] == "definite" {
                        format!("Procedure-level finding; a feasible path from main is still required. {msg}")
                    } else {
                        msg.to_owned()
                    },
                });
            }
        }
    }
    report
}
