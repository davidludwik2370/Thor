//! Source binding uses, independent of generated helpers and ownership cleanup.
use super::{position, Fix, Project};
use crate::{
    ast::{NodeId, Source, Span},
    semantics::{Ref, Resolver},
    source_uses::{names, field_label},
};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};

fn binding(resolver: &Resolver<'_>, mut symbol: usize) -> usize {
    while let Some(projection) = &resolver.symbols[symbol].projection {
        let Some(owner) = resolver.symbol(projection.owner) else {
            break;
        };
        if owner == symbol {
            break;
        }
        symbol = owner;
    }
    symbol
}


fn direct_name(source: &Source, mut id: NodeId) -> Option<NodeId> {
    while source.node(id).kind == "Paren" {
        id = source.role(id, "expr")?;
    }
    (source.node(id).kind == "Ident").then_some(id)
}

fn explicit_discard(source: &Source, mut id: NodeId) -> bool {
    while let Some(parent) = source.node(id).parent {
        if source.node(parent).kind == "Paren" {
            id = parent;
            continue;
        }
        if source.node(parent).kind != "Assignment" || source.node(parent).op != "=" {
            return false;
        }
        let targets = source.group(parent, "lhs");
        let values = source.group(parent, "rhs");
        return targets.len() == values.len()
            && values
                .iter()
                .position(|value| *value == id)
                .is_some_and(|index| {
                    direct_name(source, targets[index]).is_some_and(|name| source.text(name) == "_")
                });
    }
    false
}

// Only recognize value-only self-updates. Calls, address-taking, indexing and
// other unknown operations remain reads: they may observe or escape a value.
fn simple_reads(source: &Source, root: NodeId) -> Option<Vec<NodeId>> {
    let mut reads = vec![];
    let mut pending = vec![root];
    while let Some(id) = pending.pop() {
        let node = source.node(id);
        match node.kind.as_str() {
            "Ident" => reads.push(id),
            "Literal" | "Paren" | "Binary" => {}
            "Unary" if matches!(node.op.as_str(), "+" | "-" | "!" | "~") => {}
            _ => return None,
        }
        pending.extend(node.children.iter().copied());
    }
    Some(reads)
}

fn write_only(resolver: &Resolver<'_>, file: usize) -> HashSet<NodeId> {
    let source = &resolver.sources[file];
    let mut writes = HashSet::new();
    for (i, node) in source.nodes.iter().enumerate() {
        let id = NodeId(i);
        let (targets, values) = if node.kind == "Assignment" && node.op != "in" {
            (source.group(id, "lhs").to_vec(), source.group(id, "rhs"))
        } else if node.kind == "IncDec" {
            (source.role(id, "expr").into_iter().collect(), &[][..])
        } else {
            continue;
        };
        for (index, target) in targets.iter().enumerate() {
            let Some(name) = direct_name(source, *target) else {
                continue;
            };
            let Some(symbol) = resolver.symbol(Ref { file, node: name }) else {
                continue;
            };
            // A bare `using` field writes through its owner, not to the owner
            // binding itself. Pointer/slice/field targets are likewise reads.
            let target = &resolver.symbols[symbol];
            let owner = &resolver.sources[target.reference.file];
            if target.projection.is_some()
                || matches!(
                    owner.node(target.reference.node).kind.as_str(),
                    "Range" | "TypeSwitch"
                ) && owner.text(target.name_node).starts_with('&')
            {
                continue;
            }
            writes.insert(name);
            if targets.len() == values.len() {
                if let Some(reads) = simple_reads(source, values[index]) {
                    writes.extend(
                        reads.into_iter().filter(|node| {
                            resolver.symbol(Ref { file, node: *node }) == Some(symbol)
                        }),
                    );
                }
            }
        }
    }
    writes
}


#[derive(Default)]
pub(super) struct Analysis {
    pub(super) findings: Vec<Value>,
    pub(super) immutable_exemptions: Vec<Ref>,
    pub(super) fixes: Vec<Fix>,
    // One declaration edit can settle several individually located warnings.
    pub(super) grouped_offsets: HashMap<(usize, usize), Vec<usize>>,
}

// Edits use original binding spans, preserving iteration expressions and body
// scopes. In particular, typed indices retain their checked conversion.
fn loop_fix(
    source: &Source,
    file: usize,
    declaration: NodeId,
    name: NodeId,
    spelling: &str,
    highlight: Span,
) -> Option<Fix> {
    let names = source.group(declaration, "names");
    let index = names.iter().position(|id| *id == name)?;
    if names.len() > 2 {
        return None;
    }
    let binding = source.node(name).span;
    let mut span = binding;
    let mut replacement = source
        .slice(Span { start: binding.start, end: highlight.start })
        .strip_prefix('&')
        .unwrap_or("")
        .to_string();
    replacement.push('_');
    if index == 1 && source.role(declaration, "index_type").is_none() {
        let bindings = source.group(declaration, "bindings");
        let first = *bindings.first().unwrap_or(&names[0]);
        let second = *bindings.get(1).unwrap_or(&names[1]);
        let gap = Span { start: source.node(first).span.end, end: source.node(second).span.start };
        // Lexer comment spans are ordered and nonoverlapping. Limit searches
        // to this header instead of rescanning a file for every unused name.
        let lower = source.comments.partition_point(|comment| comment.end <= gap.start);
        let upper = source.comments.partition_point(|comment| comment.start < gap.end);
        let comments = &source.comments[lower..upper];
        let comma = source.slice(gap).match_indices(',')
            .map(|(offset, _)| gap.start + offset)
            .find(|offset| !comments.iter().any(|comment| comment.start <= *offset && *offset < comment.end))?;
        let retained = source.slice(Span { start: comma + 1, end: gap.end });
        // Keep a placeholder when a comment's newline requires the comma for
        // parsing. Otherwise preserve the comments while dropping the binding.
        if comments.is_empty() || !retained.contains(['\n','\r']) {
            span = Span { start: comma, end: source.node(second).span.end };
            replacement = if comments.is_empty() { String::new() } else { retained.to_string() };
        }
    }
    Some(Fix { file, span, replacement, rule: "iterator", names: spelling.to_string(), highlight, manual: None, borrows: Vec::new() })
}

fn procedure_value(resolver: &Resolver<'_>, mut at: Ref) -> bool {
    let mut seen = HashSet::new();
    while seen.insert(at) {
        let source = &resolver.sources[at.file];
        match source.node(at.node).kind.as_str() {
            "Paren" => {
                let Some(node) = source.role(at.node, "expr") else {
                    return false;
                };
                at.node = node;
            }
            "Procedure" => return source.role(at.node, "body").is_some(),
            "ProcedureGroup" => return true,
            "Ident" | "Selector" => {
                let Some(symbol) = resolver.symbol(at).map(|index| &resolver.symbols[index]) else {
                    return false;
                };
                if !symbol.constant {
                    return false;
                }
                let Some(node) = symbol.value else {
                    return false;
                };
                at = Ref {
                    file: symbol.reference.file,
                    node,
                };
            }
            _ => return false,
        }
    }
    false
}

fn automatic_procedure(resolver: &Resolver<'_>, index: usize) -> bool {
    let symbol = &resolver.symbols[index];
    let source = &resolver.sources[symbol.reference.file];
    symbol.name == "main" && source.node(symbol.scope).kind == "File"
        || resolver
            .attributes(symbol.reference)
            .iter()
            .any(|(name, _)| {
                matches!(
                    name.as_str(),
                    "init" | "fini" | "test" | "export" | "require"
                )
            })
        || source
            .ancestors(symbol.reference.node)
            .any(|id| source.node(id).kind == "ForeignBlock")
}

// Import removal must preserve uses in every target branch, not merely the
// active one. This scan considers original source references only, never the
// aliases and runtime adapters generated by lowering.
fn unused_imports(resolver: &mut Resolver<'_>, file: usize, names: &HashSet<NodeId>) -> Vec<Fix> {
    let source = &resolver.sources[file];
    let mut imports = vec![];
    for (i, node) in source.nodes.iter().enumerate() {
        if node.kind != "Import" || resolver.attributes(Ref{file,node:NodeId(i)})
            .iter().any(|(name,_)|name=="require") {
            continue;
        }
        let Ok(path) = crate::lower::unquote(&node.op) else {
            continue;
        };
        let explicit = source.names.get(node.name);
        let namespace = if explicit.is_empty() {
            source.import_basename(&path)
        } else {
            explicit
        }
        .to_string();
        let selections = source
            .selections
            .iter()
            .filter(|selection| {
                selection.path == node.op
                    && (node.span.start <= selection.start && selection.start < node.span.end
                        || selection.start >= node.span.end
                            && !source.nodes.iter().any(|other| {
                                other.kind == "Import"
                                    && node.span.end <= other.span.start
                                    && other.span.start < selection.start
                            }))
            })
            .collect::<Vec<_>>();
        if namespace == "_" && selections.is_empty() {
            continue;
        }
        imports.push((NodeId(i), path, namespace, selections));
    }
    if imports.is_empty() {
        return vec![];
    }
    let mut used = HashSet::new();
    for (i, node) in source.nodes.iter().enumerate() {
        let id = NodeId(i);
        let at = Ref { file, node: id };
        if node.kind != "Ident" || names.contains(&id) || field_label(resolver, at) {
            continue;
        }
        let symbol = resolver.symbol(at);
        let name = source.text(id);
        for (index, (_, path, namespace, selections)) in imports.iter().enumerate() {
            if used.contains(&index) {
                continue;
            }
            if namespace != "_" && name == namespace && symbol.is_none() {
                used.insert(index);
                continue;
            }
            if !selections.iter().any(|selection| {
                selection.wildcard || selection.names.iter().any(|item| item == name)
            }) {
                continue;
            }
            let target = resolver.package_symbol(at, path, name);
            if target.is_some() && target == symbol
                || symbol.is_none()
                    && selections.iter().any(|selection| {
                        selection.names.iter().any(|item| item == name)
                            || selection.wildcard
                                && matches!(path.as_str(), "base:builtin" | "base:intrinsics")
                    })
            {
                used.insert(index);
            }
        }
    }
    let mut fixes = vec![];
    for (index, (id, path, _, selections)) in imports.into_iter().enumerate() {
        if used.contains(&index) {
            continue;
        }
        let node = source.node(id);
        let mut end = selections
            .iter()
            .map(|selection| selection.end)
            .fold(node.span.end, usize::max);
        let highlight = Span {
            start: node.span.start,
            end,
        };
        let comments = source
            .comments
            .iter()
            .filter(|span| node.span.start <= span.start && span.end <= end)
            .map(|span| source.slice(*span))
            .collect::<Vec<_>>();
        let newline = if source.raw.contains("\r\n") {
            "\r\n"
        } else {
            "\n"
        };
        let mut replacement = comments.join(newline);
        if comments
            .last()
            .is_some_and(|comment| comment.starts_with("//"))
        {
            replacement.push_str(newline);
        }
        let mut after = end;
        while matches!(source.raw.as_bytes().get(after), Some(b' ' | b'\t')) {
            after += 1;
        }
        if source.raw.as_bytes().get(after) == Some(&b';') {
            end = after + 1;
        }
        let mut start = node.span.start;
        let line_start = source.raw[..start]
            .rfind('\n')
            .map_or(0, |offset| offset + 1);
        let line_end = source.raw[end..]
            .find('\n')
            .map_or(source.raw.len(), |offset| end + offset + 1);
        let whitespace = |text: &str| {
            text.bytes()
                .all(|byte| matches!(byte, b' ' | b'\t' | b'\r' | b'\n'))
        };
        if whitespace(&source.raw[line_start..start]) && whitespace(&source.raw[end..line_end]) {
            start = line_start;
            end = line_end;
            replacement = comments.join(newline);
            if !comments.is_empty() && source.raw[..end].ends_with('\n') {
                replacement.push_str(newline);
            }
        }
        fixes.push(Fix {
            file,
            span: Span { start, end },
            replacement,
            rule: "import",
            names: path,
            highlight,
            manual: None,
            borrows: Vec::new(),
        });
    }
    fixes
}

// An import may be dead while its line breaks are observable. The default
// argument supplying a caller location can live in a different source file.
fn preserve_import_positions(sources: &[Source], fixes: &mut Vec<Fix>) {
    if fixes.is_empty() || !sources.iter().any(|s| !s.shared_native &&
        ["#caller_location", "#location", "#line"].iter().any(|key| s.raw.contains(key))) {
        return;
    }
    fixes.retain_mut(|fix| {
        if fix.rule != "import" { return true; }
        let source = &sources[fix.file];
        let removed = source.slice(fix.span);
        let newline = if removed.contains("\r\n") { "\r\n" } else { "\n" };
        let lines = |s: &str| s.bytes().filter(|b| *b == b'\n').count();
        let Some(extra) = lines(removed).checked_sub(lines(&fix.replacement)) else {
            return false;
        };
        fix.replacement.push_str(&newline.repeat(extra));
        // Keep a following same-line call at its original column. If a
        // retained comment makes that impossible, leave the import alone.
        if !removed.ends_with('\n') && source.raw[fix.span.end..].lines().next()
            .is_some_and(|tail| !tail.trim().is_empty()) {
            let tail = |s: &str| s.rsplit('\n').next().unwrap_or("").chars().count();
            let Some(pad) = tail(removed).checked_sub(tail(&fix.replacement)) else {
                return false;
            };
            fix.replacement.push_str(&" ".repeat(pad));
        }
        true
    });
}

// Removing an unused namespace can still remove the last path to a package's
// startup or teardown code. Propagate these roots backwards once, including
// through native project files and aliases.
fn retain_observable_imports(project: &Project, resolver: &Resolver<'_>, fixes: &mut Vec<Fix>) {
    use std::path::PathBuf;

    // The argument can be a computed constant. Odin looks for a declared
    // package name anywhere in the graph, regardless of directory or alias.
    if resolver.sources.iter().any(|source| {
        source.raw.contains("is_package_imported")
            && (source.excluded
                || source.nodes.iter().enumerate().any(|(i, node)| {
                    node.kind == "Ident" && source.text(NodeId(i)) == "is_package_imported"
                }))
    }) {
        fixes.retain(|fix| fix.rule != "import");
        return;
    }
    let mut protected = HashSet::new();
    let mut uncertain = HashSet::new();
    let mut parents = HashMap::<PathBuf, Vec<PathBuf>>::new();
    let mut project_packages = HashSet::new();
    for (file, source) in resolver.sources.iter().enumerate() {
        // SDK discovery for unrelated calls can be partial.
        if source.shared_native {
            continue;
        }
        let Some(directory) = source.path.parent() else {
            continue;
        };
        project_packages.insert(directory.to_owned());
        if source.excluded {
            // Excluded files have no AST. Keep the dependency if another
            // target could introduce a lifecycle declaration or dependency.
            if source.raw.contains('@') || source.raw.contains("import") {
                protected.insert(directory.to_owned());
            }
            continue;
        }
        for (index, node) in source.nodes.iter().enumerate() {
            let id = NodeId(index);
            if node.kind == "Import" {
                let path = crate::lower::unquote(&node.op).ok();
                if let Some(child) = path.as_deref().and_then(|p| Project::referenced_directory(source, p)) {
                    parents.entry(child).or_default().push(directory.to_owned());
                } else if !matches!(path.as_deref(), Some("base:intrinsics" | "base:builtin")) {
                    uncertain.insert(directory.to_owned());
                }
            } else if node.kind == "Declaration"
                && !source.group(id, "attributes").is_empty()
                && resolver
                    .attributes(Ref { file, node: id })
                    .iter()
                    .any(|(name, _)| is_lifecycle_attribute(name))
            {
                protected.insert(directory.to_owned());
            }
        }
    }
    // The compiler loads native SDK declarations on demand. An unused import
    // (notably an image codec registering itself) need never be loaded. Inspect
    // its original package files before discarding that dependency. Read SDK
    // packages only for actual candidate edges or their project dependencies.
    let mut reachable: Vec<_> = fixes
        .iter()
        .filter(|fix| fix.rule == "import")
        .filter_map(|fix| Project::referenced_directory(&resolver.sources[fix.file], &fix.names))
        .collect();
    let mut children = HashMap::<&PathBuf, Vec<&PathBuf>>::new();
    for (child, importers) in &parents {
        for parent in importers {
            children.entry(parent).or_default().push(child);
        }
    }
    let mut seen = HashSet::new();
    while let Some(directory) = reachable.pop() {
        if !seen.insert(directory.clone()) {
            continue;
        }
        if project_packages.contains(&directory) {
            if let Some(deps) = children.get(&directory) {
                reachable.extend(deps.iter().map(|p| (*p).clone()));
            }
        } else {
            match native_package_has_hooks(project, &directory) {
                Some(true) => { protected.insert(directory); }
                None => { uncertain.insert(directory); }
                Some(false) => {}
            }
        }
    }
    for roots in [&mut protected, &mut uncertain] {
        let mut pending: Vec<_> = roots.iter().cloned().collect();
        while let Some(child) = pending.pop() {
            for parent in parents.get(&child).into_iter().flatten() {
                if roots.insert(parent.clone()) {
                    pending.push(parent.clone());
                }
            }
        }
    }
    fixes.retain_mut(|fix| {
        if fix.rule != "import" {
            return true;
        }
        let directory = Project::referenced_directory(&resolver.sources[fix.file], &fix.names);
        if directory.as_ref().is_some_and(|p| protected.contains(p)) {
            return false;
        }
        if directory.as_ref().map_or_else(
            || !matches!(fix.names.as_str(), "base:intrinsics" | "base:builtin"),
            |p| uncertain.contains(p),
        ) {
            fix.manual = Some("the imported package or one of its dependencies may have initialization or other load-time effects");
        }
        true
    });
}

// Avoid walking an entire SDK for a namespace that is unused. A native package
// with dependencies beyond Odin's builtins and implicit runtime needs review.
// This fast path recognizes only unambiguous imports. Unfamiliar formatting,
// aliases and even an ambiguous mention in a comment may conservatively opt out.
fn has_unverified_package_import(raw: &str) -> bool {
    raw.match_indices("import").any(|(start, word)| {
        let prefix = raw[..start].rsplit('\n').next().unwrap_or("").trim();
        if prefix == "foreign" { return false; }
        let rest = raw[start + word.len()..].trim_start();
        !["\"base:builtin\"", "\"base:intrinsics\"", "\"base:runtime\""]
            .iter().any(|path| rest.starts_with(path))
    })
}

fn native_package_has_hooks(project: &Project, directory: &std::path::Path) -> Option<bool> {
    let mut unverified = false;
    for file in std::fs::read_dir(directory).ok()? {
        let path = file.ok()?.path();
        if path.extension().is_none_or(|ext| ext != "odin") {
            continue;
        }
        let raw = std::fs::read_to_string(&path).ok()?;
        unverified |= has_unverified_package_import(&raw);
        if !raw.contains('@')
            || !raw
                .split(|c: char| c != '_' && !c.is_alphanumeric())
                .any(is_lifecycle_attribute)
        {
            continue;
        }
        let source = project
            .frontend
            .parse_overlay(&path, false, Some(&raw))
            .ok()?;
        if source.excluded
            || source.nodes.iter().enumerate().any(|(i, node)| {
                node.kind == "Attribute"
                    && source.group(NodeId(i), "elems").iter().any(|e| {
                        is_lifecycle_attribute(source.text(source.role(*e, "field").unwrap_or(*e)))
                    })
            })
        {
            return Some(true);
        }
    }
    (!unverified).then_some(false)
}

fn is_lifecycle_attribute(name: &str) -> bool {
    matches!(name, "init" | "fini" | "require" | "export")
}

pub(super) fn analyze(project: &Project, include_unused: bool) -> Analysis {
    let root = if project.options.entry.is_file() {
        project.options.entry.parent().unwrap()
    } else {
        &project.options.entry
    };
    let mut resolver = project.resolver();
    resolver.set_evaluations(project.evaluated.clone());
    resolver.prepare_contexts();
    let queries = resolver.begin_symbol_queries();
    let mut candidates = HashMap::new();
    let mut types = HashSet::new();
    let mut procedures = HashSet::new();
    let mut used = HashSet::new();
    let mut self_referenced = HashSet::new();
    for (index, symbol) in resolver.symbols.iter().enumerate() {
        let source = &project.sources[symbol.reference.file];
        if !source.thor
            || source.excluded
            || !source.path.starts_with(root)
            || symbol.result
            || symbol.projection.is_some()
            || crate::unused_attributes::marked(source, symbol.reference.node)
        {
            continue;
        }
        let local = match source.node(symbol.reference.node).kind.as_str() {
            "Declaration" | "Range" | "TypeSwitch" => source
                .ancestors(symbol.reference.node)
                .find(|id| {
                    matches!(
                        source.node(*id).kind.as_str(),
                        "Procedure" | "StructType" | "File"
                    )
                })
                .is_some_and(|id| source.node(id).kind == "Procedure"),
            "Field" => {
                symbol.parameter
                    && source.node(symbol.scope).kind == "Procedure"
                    && source.role(symbol.scope, "body").is_some()
            }
            _ => false,
        };
        let datatype = include_unused
            && source.node(symbol.reference.node).kind == "Declaration"
            && symbol.constant
            && symbol.value.is_some_and(|node| {
                resolver.denotes_type(Ref {
                    file: symbol.reference.file,
                    node,
                })
            });
        let procedure = include_unused
            && !datatype
            && symbol.constant
            && source.node(symbol.reference.node).kind == "Declaration"
            && symbol.value.is_some_and(|node| {
                procedure_value(
                    &resolver,
                    Ref {
                        file: symbol.reference.file,
                        node,
                    },
                )
            });
        if local || datatype || procedure {
            candidates.insert((symbol.reference, symbol.name.clone()), index);
            if datatype {
                types.insert(index);
            }
            if procedure {
                procedures.insert(index);
                if automatic_procedure(&resolver, index) {
                    used.insert(index);
                }
            }
        }
    }
    let mut observed = HashSet::new();
    let mut certain_names = HashSet::new();
    let mut import_fixes = vec![];
    let mut comprehension_loops = HashSet::new();
    let mut written = HashSet::new();
    let mut inactive_uses: HashMap<(usize, &str), Vec<usize>> = HashMap::new();
    let mut possible_members = HashSet::new();
    let test_imports=project.frontend.test && project.options.flags.iter().any(|flag|flag=="-all-packages");
    for (file, source) in project.sources.iter().enumerate() {
        if source.excluded || !source.path.starts_with(root) {
            continue;
        }
        let names = names(source);
        // With native all-package test discovery, an import is itself a test
        // root even when no declaration is referenced. Removing it can erase
        // an entire imported suite (or leave the backend with no tests).
        if include_unused && source.thor && !test_imports {
            import_fixes.extend(unused_imports(&mut resolver, file, &names));
        }
        let writes = write_only(&resolver, file);
        if include_unused {
            written.extend(writes.iter().filter_map(|node| resolver.symbol(Ref { file, node: *node })));
        }
        let mut pending = vec![(NodeId(0), true)];
        while let Some((id, certain)) = pending.pop() {
            let node = source.node(id);
            if node.kind == "Comprehension" {
                if let Some(node) = source.role(id, "loop") {
                    comprehension_loops.insert(Ref { file, node });
                }
            }
            if certain && names.contains(&id) {
                certain_names.insert(Ref { file, node: id });
            }
            if matches!(node.kind.as_str(), "When" | "WhenExpr") {
                if let Some(cond) = source.role(id, "cond") {
                    pending.push((cond, certain));
                    let selected =
                        resolver.context_condition(Ref { file, node: cond }, &Default::default());
                    let arms = if node.kind == "When" {
                        ["body", "else"]
                    } else {
                        ["x", "y"]
                    };
                    for (index, role) in arms.into_iter().enumerate() {
                        if let Some(arm) = source.role(id, role) {
                            if selected.is_none_or(|value| value == (index == 0)) {
                                pending.push((arm, certain && selected.is_some()));
                            } else if include_unused {
                                // Inactive code can bind differently on another target. Preserve
                                // any local that an identifier in its scope could refer to.
                                for child in std::iter::once(arm).chain(source.descendants(arm)) {
                                    if source.node(child).kind == "Ident" && !names.contains(&child) {
                                        inactive_uses.entry((file, source.text(child))).or_default()
                                            .push(source.node(child).span.start);
                                    }
                                }
                            }
                        }
                    }
                    continue;
                }
            }
            // Unknown compile-time selections can depend on generic/native
            // facts. Count potential uses but do not warn inside their arms.
            let certain =
                certain && !matches!(node.kind.as_str(), "CompileSwitch" | "CompileSwitchExpr");
            if node.kind == "Selector"
                || node.kind == "Ident"
                    && !names.contains(&id)
                    && !writes.contains(&id)
                    && !field_label(&mut resolver, Ref { file, node: id })
            {
                if let Some(symbol) = resolver.symbol(Ref { file, node: id }) {
                    let owner = &resolver.symbols[binding(&resolver, symbol)];
                    if let Some(index) = candidates.get(&(owner.reference, owner.name.clone())) {
                        if (types.contains(index) || procedures.contains(index))
                            && owner.reference.file == file
                            && source.node(owner.reference.node).span.contains(node.span)
                        {
                            self_referenced.insert(*index);
                            continue; // Self references alone are not a use.
                        }
                        used.insert(*index);
                        if resolver.symbols[symbol].projection.is_some()
                            || !explicit_discard(source, id)
                        {
                            observed.insert(*index);
                        }
                    }
                } else if node.kind == "Ident" && source.text(id) != "_" {
                    // Generic using parameters can promote fields only
                    // known at specialization. Track unresolved uses in
                    // this body, without inventing a shared binding.
                    if let Some(proc) = source.ancestors(id).find(|p| source.node(*p).kind=="Procedure") {
                        if source.role(proc,"body").is_some_and(|body| source.is_descendant(id,body)) {
                            possible_members.insert(Ref {file,node:proc});
                        }
                    }
                }
            }
            pending.extend(node.children.iter().map(|child| (*child, certain)));
        }
    }
    if import_fixes.iter().any(|fix| fix.rule == "import") {
        retain_observable_imports(project, &resolver, &mut import_fixes);
        preserve_import_positions(resolver.sources, &mut import_fixes);
    }
    let mut analysis = Analysis {
        fixes: import_fixes,
        ..Analysis::default()
    };
    for offsets in inactive_uses.values_mut() { offsets.sort_unstable(); }
    // An application declaration is also visible to sibling files. Excluded
    // test/target files have source text but may have no usable syntax tree.
    let mut inactive_package_names = HashSet::new();
    if !types.is_empty() || !procedures.is_empty() {
        for &(file, name) in inactive_uses.keys() {
            if project.sources[file].path.parent() == Some(root) {
                inactive_package_names.insert(name);
            }
        }
        for source in project.sources.iter().filter(|s| s.excluded && s.path.parent() == Some(root)) {
            inactive_package_names.extend(source.raw.split(|c: char| c != '_' && !c.is_alphanumeric())
                .filter(|name| !name.is_empty()));
        }
    }
    let mut entire_entry_package = None;
    let mut unreferenced = HashMap::<Ref, usize>::new();
    for index in candidates.values() {
        let symbol = &resolver.symbols[*index];
        let at = Ref {
            file: symbol.reference.file,
            node: symbol.name_node,
        };
        if !certain_names.contains(&at) {
            continue;
        }
        // Unused names and bindings used only in direct discards receive
        // no immutable advice. Any ordinary use makes them eligible again.
        if !observed.contains(index) && !types.contains(index) {
            analysis.immutable_exemptions.push(at);
        }
        if used.contains(index) {
            continue;
        }
        let source = &project.sources[at.file];
        if symbol.parameter && source.node(symbol.reference.node).data["using_field"] == true
            && possible_members.contains(&Ref { file: at.file, node: symbol.scope })
            && symbol.annotation.is_some_and(|ty|
                source.node(ty).kind == "PolyType" || source.descendants(ty)
                    .any(|id| source.node(id).kind == "PolyType"))
        {
            continue;
        }
        let mut span = source.node(at.node).span;
        // Reference loop bindings include '&' in their binding node.
        span.start += source.slice(span).len() - symbol.name.len();
        if include_unused && source.node(symbol.reference.node).kind == "Range"
            && !comprehension_loops.contains(&symbol.reference)
        {
            if let Some(fix) = loop_fix(source, at.file, symbol.reference.node, symbol.name_node, &symbol.name, span) {
                analysis.fixes.push(fix);
            }
        }
        let datatype = types.contains(index);
        let procedure = procedures.contains(index);
        let declaration = source.node(symbol.reference.node);
        let mark_definition = (datatype || procedure) && !self_referenced.contains(index)
            && !(datatype && automatic_procedure(&resolver, *index))
            && (source.ancestors(symbol.reference.node).any(|id| source.node(id).kind == "Procedure")
                || resolver.file_private_declaration(symbol.reference)
                || source.path.parent() == Some(root) && source.names.get(source.node(NodeId(0)).name) == "main"
                    && !inactive_package_names.contains(symbol.name.as_str())
                    && *entire_entry_package.get_or_insert_with(|| {
                        project.options.entry.is_dir()
                            || crate::project::package_files(root, false, &project.options.overlays)
                                .is_ok_and(|files| files.len() == 1 && files[0] == project.options.entry)
                    }));
        if include_unused && declaration.kind == "Declaration" && (declaration.mutable || declaration.immutable || mark_definition)
            && !written.contains(index) && declaration.data["using_field"] != true
            && !inactive_uses.get(&(at.file, symbol.name.as_str())).is_some_and(|offsets| {
                let scope = source.node(symbol.scope).span;
                let first = offsets.partition_point(|offset| *offset < scope.start);
                offsets.get(first).is_some_and(|offset| *offset < scope.end)
            })
        {
            *unreferenced.entry(symbol.reference).or_default() += 1;
        }
        let message = if datatype {
            format!("Type '{}' declared but not used", symbol.name)
        } else if procedure {
            format!("Procedure '{}' declared but not used", symbol.name)
        } else {
            format!("'{}' declared but not used", symbol.name)
        };
        analysis.findings.push(json!({"type":"warning", "stage":"vet", "code":if datatype {"thor/unused-type"} else if procedure {"thor/unused-procedure"} else {"thor/unused"},
            "pos":position(source, span), "msgs":[message]}));
    }
    for (at, count) in unreferenced {
        let source = &project.sources[at.file];
        let mut names = source.group(at.node, "names").iter().copied().filter(|id| source.text(*id) != "_");
        // @(unused) forbids references to every name in the declaration.
        if names.clone().count() != count { continue; }
        let first = names.next().unwrap();
        let highlight = source.node(first).span;
        let start = source.node(at.node).span.start;
        let spellings = std::iter::once(first).chain(names.clone()).map(|id| source.text(id)).collect::<Vec<_>>();
        if count > 1 {
            analysis.grouped_offsets.insert((at.file, highlight.start), names.map(|id| source.node(id).span.start).collect());
        }
        analysis.fixes.push(Fix {
            file: at.file, span: Span::new(start, start), replacement: "@(unused) ".into(),
            rule: "unused", names: spellings.join(", "), highlight, manual: None, borrows: Vec::new(),
        });
    }
    for fix in analysis.fixes.iter().filter(|fix| fix.rule == "import") {
        if fix.manual.is_some() {
            analysis.findings.push(fix.diagnostic(&project.sources, &mut HashMap::new(), false));
            continue;
        }
        analysis.findings.push(
            json!({"type":"warning", "stage":"vet", "code":"thor/unused-import",
            "pos":position(&project.sources[fix.file], fix.highlight), "msgs":[fix.message()]}),
        );
    }
    analysis.fixes.retain(|fix| fix.manual.is_none());
    analysis.findings.sort_by_key(|finding| {
        (
            finding["pos"]["file"].as_str().unwrap().to_string(),
            finding["pos"]["offset"].as_u64().unwrap(),
        )
    });
    resolver.end_symbol_queries(queries);
    analysis
}
