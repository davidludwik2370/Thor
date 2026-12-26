//! Report actual lexical targets and contextual types from a production parser response.
use serde_json::json;
use std::{env, fs, path::PathBuf};
use thor_compiler::{
    ast::{NodeId, Source},
    semantics::{Ref, Resolver, Substitutions, Type},
};

// Independent of both the production span index and its descendant intervals.
// Keep the slow all-pairs scan confined to short regression fixtures.
fn check_roles(src: &Source) {
    for (i, node) in src.nodes.iter().enumerate() {
        let owner = NodeId(i);
        for (name, span) in node.spans.iter() {
            let mut fallback = None;
            let mut child = None;
            for (j, candidate) in src.nodes.iter().enumerate() {
                if j == i || candidate.span != *span {
                    continue;
                }
                fallback.get_or_insert(NodeId(j));
                let mut cursor = candidate.parent;
                while let Some(parent) = cursor {
                    if parent == owner {
                        child = Some(NodeId(j));
                        break;
                    }
                    cursor = src.node(parent).parent;
                }
                if child.is_some() {
                    break;
                }
            }
            let expected = child.or(fallback);
            let parsed = src.role(owner, name);
            let queried = src.at(*span, owner);
            assert_eq!(parsed, expected, "role {name} of row {i}");
            assert_eq!(queried, expected, "span lookup for {name} of row {i}");
        }
    }
}

// Compare every field consumed from a real Source. frontend_info alone can
// agree even when the packed arena loses an occurrence or a derived flag.
fn observe_syntax(src: &Source) -> serde_json::Value {
    let mut rows = vec![];
    for (i, n) in src.nodes.iter().enumerate() {
        let children: Vec<_> = n.children.iter().map(|id| id.0).collect();
        let expected: Vec<_> = src.nodes.iter().enumerate()
            .filter_map(|(j, r)| (r.parent == Some(NodeId(i))).then_some(j)).collect();
        assert_eq!(children, expected, "packed children at row {i}");
        let roles: Vec<_> = n.roles.iter().map(|(k,v)| (k,v.0)).collect();
        let spans: Vec<_> = n.spans.iter().map(|(k,s)| (k,s.start,s.end)).collect();
        let groups: Vec<_> = n.lists.iter().map(|(k,g)|
            (k,g.iter().map(|id| id.0).collect::<Vec<_>>())).collect();
        let below: Vec<_> = src.descendants(NodeId(i)).map(|id| id.0).collect();
        rows.push(json!([n.kind.as_str(), n.span.start, n.span.end, n.parent.map(|id|id.0),
            children, roles, spans, groups, n.op, src.names.get(n.name), n.mutable,
            n.immutable, *n.data, below, src.position(n.span.start), src.position(n.span.end)]));
    }
    let edits: Vec<_> = src.edits.iter().map(|e|(e.span.start,e.span.end,&e.text)).collect();
    let comments: Vec<_> = src.comments.iter().map(|s|(s.start,s.end)).collect();
    let selections: Vec<_> = src.selections.iter().map(|s|
        (s.start,s.end,s.wildcard,&s.package_name,&s.path,&s.names,&s.positions)).collect();
    json!([src.frontend_info(), src.info, rows, edits, comments, selections,
        src.path, src.raw, src.thor, src.prefix, src.excluded])
}

fn syntax_cache(mut args: impl Iterator<Item=std::ffi::OsString>) {
    use thor_compiler::frontend::Frontend;
    let executable = PathBuf::from(args.next().unwrap());
    let root = PathBuf::from(args.next().unwrap());
    let parser = Frontend {
        executable, workers: Default::default(), toolchain_probe: None, odin_syntax: false,
        fingerprint: "syntax-test".into(), odin: "odin".into(), odin_root: String::new(),
        cache_dir: None, normalized_cache: false, test: false, target: None,
        project_name: "main".into(),
    };
    for path in args.map(PathBuf::from) {
        let fresh = parser.parse(&path, false).unwrap();
        let expected = observe_syntax(&fresh);
        for normalized_cache in [false, true] {
            let cache_dir = Some(root.join(if normalized_cache { "arena" } else { "raw" }));
            let mut write = Frontend { cache_dir, normalized_cache, ..parser.clone() };
            let first = write.parse(&path, false).unwrap();
            let actual = observe_syntax(&first);
            assert_eq!(actual, expected, "first parse of {path:?}");
            // A reparse here would hide a cache miss. Give each replay a fresh
            // worker pool and no executable, retaining the identical request.
            write.workers = Default::default();
            write.executable = root.join("absent");
            let reused = write.parse(&path, false).unwrap();
            let actual = observe_syntax(&reused);
            assert_eq!(actual, expected, "reuse of {path:?}, normalized={normalized_cache}");
            if !normalized_cache {
                write.normalized_cache = true;
                let promoted = write.parse(&path, false).unwrap();
                let actual = observe_syntax(&promoted);
                assert_eq!(actual, expected, "promotion of {path:?}");
            }
        }
        println!("{}", fresh.nodes.len());
    }
}

fn main() {
    let mut args = env::args_os().skip(1).peekable();
    if args.next_if(|p| p == "--syntax-cache").is_some() {
        syntax_cache(args);
        return;
    }
    let unified = args.next_if(|p| p == "--unified").is_some();
    let composed = unified || args.next_if(|p| p == "--composed").is_some();
    let instances = args.next_if(|p| p == "--instances").is_some();
    if composed || instances || args.next_if(|p| p == "--project").is_some() {
        project(&args.next().expect("missing request"), instances, composed, unified);
        return;
    }
    if args.next_if(|p| p == "--dispatch").is_some() {
        dispatch(&args.next().expect("missing input manifest"));
        return;
    }
    let locals = args.next_if(|p| p == "--locals").is_some();
    let memo = args.next_if(|p| p == "--memo").is_some();
    let table = args.next_if(|p| p == "--table").is_some();
    let roles_only = args.next_if(|p| p == "--roles").is_some();
    let calls = args.next_if(|p| p == "--calls").is_some();
    while let Some(path) = args.next() {
        let raw = fs::read_to_string(&path).unwrap();
        let packet = fs::read(args.next().expect("missing parser response")).unwrap();
        let sources = [Source::from_frontend(
            PathBuf::from(path),
            raw,
            serde_json::from_slice(&packet).unwrap(),
            true,
        )
        .unwrap()];
        let src = &sources[0];
        check_roles(src);
        if roles_only {
            println!("{}", src.nodes.len());
            continue;
        }
        let mut r = Resolver::new(&sources);
        if locals {
            // Export the actual symbol table answers, including the LHS
            // position assigned by Rust. Blanks have no symbol.
            let mut ids = vec![];
            let mut decls = vec![];
            for (i, node) in src.nodes.iter().enumerate() {
                if node.kind == "Declaration" {
                    decls.push((i, node.immutable));
                }
                if node.kind != "Ident" { continue; }
                let site = Ref {file: 0, node: NodeId(i)};
                let target = r.symbol(site).map(|k| {
                    let sym = &r.symbols[k];
                    (src.node(sym.name_node).span.start, sym.reference.node.0, sym.index)
                });
                let t = r.specialized_type(site, &Default::default());
                ids.push((i, node.span.start, src.text(site.node), target, ty(&sources, &t)));
            }
            println!("{}", json!([src.prefix, ids, decls]));
            continue;
        }
        if memo {
            let sites: Vec<_> = src.nodes.iter().enumerate()
                .filter(|(_, n)| n.kind == "Ident")
                .map(|(i, _)| Ref { file: 0, node: NodeId(i) }).collect();
            let schedule: Vec<_> = sites.iter().chain(sites.iter().rev())
                .chain(sites.iter().step_by(2)).copied().collect();
            let answers = r.resolve_symbols(&schedule);
            let cold = Resolver::new(&sources);
            let mut observed = Vec::new();
            for (site, result) in schedule.iter().zip(answers) {
                let direct = cold.symbol(*site);
                if result != direct {
                    panic!("cached resolution differs at {site:?}: {result:?} vs {direct:?}");
                }
                let identity = result.map(|k| {
                    let s = &r.symbols[k];
                    (s.reference.node.0, s.name_node.0)
                });
                observed.push((site.node.0, identity));
            }
            println!("{}", json!(observed));
            continue;
        }
        let mut links = Vec::new();
        for (i, n) in src.nodes.iter().enumerate() {
            if table {
                let id = NodeId(i);
                let at = Ref { file: 0, node: id };
                let target = if n.kind == "Ident" {
                    r.lookup(at, src.text(id)).map(|k| {
                        let s = &r.symbols[k];
                        (s.reference.node.0, s.name_node.0)
                    })
                } else {
                    None
                };
                let mut scopes = Vec::new();
                for site in std::iter::once(id).chain(src.ancestors(id)) {
                    if thor_compiler::semantics::is_scope(src, site) {
                        scopes.push(site.0);
                    }
                }
                let roles: Vec<_> = n.roles.iter().map(|(key, value)| (key, value.0)).collect();
                let groups: Vec<_> = n
                    .lists
                    .iter()
                    .map(|(key, values)| (key, values.iter().map(|v| v.0).collect::<Vec<_>>()))
                    .collect();
                links.push(json!([n.kind.as_str(), scopes, target, roles, groups]));
                continue;
            }
            if calls {
                if n.kind == "Call" {
                    let at = Ref {
                        file: 0,
                        node: NodeId(i),
                    };
                    let mut rounds = Vec::new();
                    for _ in 0..2 {
                        let candidates = r.call_plans(at, &Default::default());
                        let plans: Vec<_> = candidates
                            .into_iter()
                            .map(|plan| {
                                let start = src.node(plan.procedure.node).span.start;
                                let bindings: Vec<_> = plan
                                    .bindings
                                    .iter()
                                    .map(|(key, ty)| (key, format!("{ty:?}")))
                                    .collect();
                                json!([start, bindings])
                            })
                            .collect();
                        rounds.push(plans);
                    }
                    links.push(json!([src.text(at.node), rounds]));
                }
                continue;
            }
            if n.kind != "Ident" {
                continue;
            }
            let at = Ref {
                file: 0,
                node: NodeId(i),
            };
            let sym = r.symbol(at).map(|id| {
                let s = &r.symbols[id];
                (
                    src.node(s.name_node).span.start,
                    s.scope.0,
                    s.reference.node.0,
                )
            });
            let ty = r.specialized_type(at, &Default::default());
            let tag = match &ty {
                Type::Scalar { name, .. } => name.to_string(),
                Type::Pointer(t) if matches!(t.as_ref(), Type::Slice(e) if matches!(e.as_ref(), Type::Scalar{name,..} if name.as_str()=="int")) => {
                    "^[]int".into()
                }
                Type::Slice(t) if matches!(t.as_ref(),Type::Scalar{name,..} if name.as_str()=="int") => {
                    "[]int".into()
                }
                _ => format!("{ty:?}"),
            };
            links.push(json!([n.span.start, src.text(at.node), sym, tag]));
        }
        println!("{}", json!(links));
    }
}

// One ordered set of source files and a fresh resolver per configuration.
// All identities use the file index and the original UTF-8 byte position.
fn dispatch(path: &std::ffi::OsStr) {
    type Request = (Vec<Vec<String>>, Vec<(PathBuf, PathBuf)>);
    let (configs, files): Request = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    let sources = files
        .into_iter()
        .map(|(source, packet)| {
            let raw = fs::read_to_string(&source).unwrap();
            let tree = serde_json::from_slice(&fs::read(packet).unwrap()).unwrap();
            Source::from_frontend(source, raw, tree, true).unwrap()
        })
        .collect::<Vec<_>>();
    let runs = configs
        .iter()
        .map(|flags| observe(&sources, flags))
        .collect::<Vec<_>>();
    println!("{}", serde_json::to_string(&runs).unwrap());
}

// Project-wide observation with exact file and node IDs. Read the parser
// response back from the actual Source in both cold and reloaded projects.
fn unified_run(sources: &[Source], r: &Resolver<'_>) -> serde_json::Value {
    let mut packets = Vec::new();
    let mut sites = Vec::new();
    for (file, src) in sources.iter().enumerate() {
        if src.excluded {
            packets.push(serde_json::Value::Null);
            continue;
        }
        check_roles(src);
        let mut rows = Vec::new();
        for (i, n) in src.nodes.iter().enumerate() {
            let node = NodeId(i);
            if matches!(n.kind.as_str(), "Ident" | "PolyType" | "Selector") {
                sites.push(Ref { file, node });
            }
            let scopes: Vec<_> = std::iter::once(node)
                .chain(src.ancestors(node))
                .filter(|&id| thor_compiler::semantics::is_scope(src, id))
                .map(|id| id.0)
                .collect();
            let roles: Vec<_> = n.roles.iter().map(|(k, v)| (k, v.0)).collect();
            let groups: Vec<_> = n.lists.iter()
                .map(|(k, vs)| (k, vs.iter().map(|v| v.0).collect::<Vec<_>>()))
                .collect();
            rows.push(json!([n.kind.as_str(), scopes, roles, groups]));
        }
        packets.push(json!([src.raw, src.frontend_info(), rows]));
    }
    let schedule: Vec<_> = sites.iter().chain(sites.iter().rev())
        .chain(sites.iter().step_by(2)).copied().collect();
    let batch = r.resolve_symbols(&schedule);
    if schedule.len() != batch.len() {
        panic!("missing project lookup results");
    }
    let mut answers = Vec::new();
    for (site, cached) in schedule.into_iter().zip(batch) {
        let direct = r.symbol(site);
        if direct != cached {
            panic!("inconsistent project answer at {site:?}");
        }
        let hit = direct.map(|id| {
            let s = &r.symbols[id];
            (s.reference.file, s.reference.node.0, s.name_node.0)
        });
        answers.push(((site.file, site.node.0), hit));
    }
    json!([packets, answers])
}


// No packet or ordered source list is supplied to the production loader.
// Repeat discovery to exercise the parser cache and repeat lookup separately.
fn project(path: &std::ffi::OsStr, instances: bool, composed: bool, unified: bool) {
    use std::collections::BTreeMap;
    use thor_compiler::project::{Options, Project};
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap();
    let (base, entry, cache, flags, overlays): (
        PathBuf,
        PathBuf,
        PathBuf,
        Vec<String>,
        BTreeMap<PathBuf, String>,
    ) = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    // Discovery returns canonical source paths, including through directory
    // aliases such as /var on macOS. Use the same spelling for the listing.
    let base = thor_compiler::project::canonicalize(&base).unwrap_or(base);
    let mut runs = Vec::new();
    for _ in 0..2 {
        let project = Project::new(Options {
            native_policy_probe: false,
            native_policy_only: false,
            odin_compatible: false,
            command: "check".into(),
            entry: entry.clone(),
            output: None,
            cache: Some(cache.clone()),
            odin: std::env::var("THOR_ODIN").unwrap_or_else(|_| "odin".into()),
            flags: flags.clone(),
            args: vec![],
            no_cache: false,
            json: true,
            root: root.into(),
            maps: false,
            tracking: "off".into(),
            no_sanitize: true,
            overlays: overlays.clone(),
            editor_info: false,
            run_timeout: std::time::Duration::from_secs(5),
            comptime: Default::default(),
            fn_safety: Default::default(),
            clear_cache: false,
            cache_report: false,
            raw_diagnostics: false,
            vet: None,
            vet_apply: false,
            vet_ask: false,
            unverified: Default::default(),
        })
        .expect("project discovery");

        let listing = project
            .sources
            .iter()
            .map(|source| {
                if composed && source.path == root.join("runtime/intrinsics/intrinsics.thor") {
                    return (
                        "runtime/intrinsics/intrinsics.thor".to_string(),
                        !source.excluded,
                    );
                }
                let relative = source
                    .path
                    .strip_prefix(&base)
                    .expect("observed source outside the project base")
                    .to_str()
                    .unwrap()
                    .replace('\\', "/");
                (relative, !source.excluded)
            })
            .collect::<Vec<_>>();
        if composed {
            let mut resolver = Resolver::with_flags(&project.sources, &flags);
            let cold = composed_calls(&project.sources, &mut resolver);
            let warm = composed_calls(&project.sources, &mut resolver);
            if unified {
                let packet = unified_run(&project.sources, &resolver);
                runs.push(json!([listing, [cold, warm], packet]));
            } else {
                runs.push(json!([listing, [cold, warm]]));
            }
        } else if instances {
            // Ask the same resolver in alternating contexts to catch cross-key
            // cache reuse. The independent reader chooses the applicable rows.
            let mut resolver = Resolver::with_flags(&project.sources, &flags);
            let mut queries = Vec::new();
            for name in [None, Some("int"), Some("i32"), Some("int"), None] {
                let mut context = Substitutions::new();
                if let Some(name) = name {
                    context.insert(
                        "T".into(),
                        Type::Scalar {
                            name: name.into(),
                            untyped: false,
                        },
                    );
                }
                queries.push(observe_in(&project.sources, &mut resolver, &context));
            }
            // A callback value can name either of two declarations with
            // identical signatures. Record lexical links independently of
            // the type of the eventual indirect call.
            let source = &project.sources[0];
            let mut links = Vec::new();
            for (i, n) in source.nodes.iter().enumerate() {
                if n.kind != "Ident" {
                    continue;
                }
                if let Some(id) = resolver.symbol(Ref {
                    file: 0,
                    node: NodeId(i),
                }) {
                    let s = &resolver.symbols[id];
                    let file = s.reference.file;
                    let offset = project.sources[file].node(s.name_node).span.start;
                    links.push((n.span.start, (file, offset)));
                }
            }
            runs.push(json!([listing, queries, links]));
        } else {
            runs.push(json!([listing, observe(&project.sources, &flags)]));
        }
    }
    println!("{}", serde_json::to_string(&runs).unwrap());
}

fn observe(sources: &[Source], flags: &[String]) -> Vec<Vec<serde_json::Value>> {
    let mut resolver = Resolver::with_flags(sources, flags);
    observe_in(sources, &mut resolver, &Substitutions::new())
}

fn observe_in(
    sources: &[Source],
    r: &mut Resolver<'_>,
    context: &Substitutions,
) -> Vec<Vec<serde_json::Value>> {
    let location = |at: Ref| (at.file, sources[at.file].node(at.node).span.start);
    fn shape(t: &Type) -> String {
        match t {
            Type::Scalar { name, untyped } => format!("{}{name}", if *untyped { "?" } else { "" }),
            Type::Slice(x) => format!("[]{}", shape(x)),
            Type::Dynamic(x) => format!("[dynamic]{}", shape(x)),
            Type::Pointer(x) => format!("^{}", shape(x)),
            Type::Unknown => "?".into(),
            other => format!("{other:?}"),
        }
    }
    let mut rounds = Vec::new();
    for _ in 0..2 {
        let mut calls = Vec::new();
        for (file, src) in sources.iter().enumerate() {
            if src.excluded {
                continue;
            }
            for (i, n) in src.nodes.iter().enumerate() {
                if n.kind != "Call" {
                    continue;
                }
                let at = Ref {
                    file,
                    node: NodeId(i),
                };
                let Some(callee) = src.role(at.node, "callee") else {
                    continue;
                };
                if src.text(callee) == "#config" || !r.active_definition(at) {
                    continue;
                }
                let target = r.symbol(Ref { file, node: callee }).map(|id| {
                    let s = &r.symbols[id];
                    location(Ref {
                        node: s.name_node,
                        ..s.reference
                    })
                });
                let mut plans = Vec::new();
                for plan in r.call_plans(at, context) {
                    let bindings = plan
                        .bindings
                        .iter()
                        .map(|(k, v)| (k, shape(v)))
                        .collect::<Vec<_>>();
                    let args = plan
                        .arguments
                        .iter()
                        .map(|g| g.iter().copied().map(location).collect::<Vec<_>>())
                        .collect::<Vec<_>>();
                    plans.push(json!([location(plan.procedure), bindings, args]));
                }
                let result = r.specialized_result(at, 0, context);
                calls.push(json!([location(at), target, plans, shape(&result)]));
            }
        }
        rounds.push(calls);
    }
    rounds
}

fn ty(src: &[Source], t: &Type) -> String {
    match t {
        Type::Scalar { name, untyped } | Type::String { name, untyped } => {
            format!("{}{name}", if *untyped { "?" } else { "" })
        }
        Type::Procedure(at) => {
            format!("proc@{}:{}", at.file, src[at.file].node(at.node).span.start)
        }
        Type::Function(at, captures) if captures.is_empty() => {
            format!("fn@{}:{}", at.file, src[at.file].node(at.node).span.start)
        }
        Type::Enum(at) => format!("enum@{}:{}", at.file, src[at.file].node(at.node).span.start),
        Type::Struct(at) => format!("@{}:{}", at.file, src[at.file].node(at.node).span.start),
        Type::Nominal(at, base) => format!(
            "distinct@{}:{}({})",
            at.file,
            src[at.file].node(at.node).span.start,
            ty(src, base)
        ),
        Type::Record(at, args) => {
            let rendered = args
                .iter()
                .map(|(name, value)| format!("{name}={}", ty(src, value)))
                .collect::<Vec<_>>()
                .join(",");
            format!(
                "@{}:{}({rendered})",
                at.file,
                src[at.file].node(at.node).span.start
            )
        }
        Type::Map { key, value } => format!("map[{}]{}", ty(src, key), ty(src, value)),
        Type::Array {
            elem,
            length: Some(n),
        } => format!("[{n}]{}", ty(src, elem)),
        Type::Slice(x) => format!("[]{}", ty(src, x)),
        Type::Dynamic(x) => format!("[dynamic]{}", ty(src, x)),
        Type::Pointer(x) => format!("^{}", ty(src, x)),
        Type::Unknown => "?".into(),
        other => format!("{other:?}"),
    }
}

// Enumerate monomorphic bodies and concrete callees. The checker derives the
// required roots and successors from source. No specialization graph, type
// bindings or procedure identities are fed to the compiler by the checker.
fn composed_calls(sources: &[Source], r: &mut Resolver<'_>) -> Vec<serde_json::Value> {
    use std::collections::{HashSet, VecDeque};

    let loc = |at: Ref| (at.file, sources[at.file].node(at.node).span.start);
    let render = |bs: &Substitutions| {
        bs.iter()
            .map(|(k, t)| (k.clone(), ty(sources, t)))
            .collect::<Vec<_>>()
    };
    let mut queue = VecDeque::new();
    for (file, src) in sources.iter().enumerate() {
        if src.excluded {
            continue;
        }
        for (i, node) in src.nodes.iter().enumerate() {
            if node.kind != "Procedure"
                || src
                    .ancestors(NodeId(i))
                    .any(|j| src.node(j).kind == "Procedure")
            {
                continue;
            }
            let at = Ref {
                file,
                node: NodeId(i),
            };
            let Some(sig) = src.role(at.node, "type") else {
                continue;
            };
            if !src.descendants(sig).any(|j| src.node(j).kind == "PolyType")
                && r.active_definition(at)
            {
                queue.push_back((at, Substitutions::new()));
            }
        }
    }
    let mut seen = HashSet::new();
    let mut output = vec![];
    while let Some((owner, ctx)) = queue.pop_front() {
        if !seen.insert((owner, ctx.clone())) {
            continue;
        }
        if seen.len() > 4096 {
            panic!("instance fixture exceeds observer capacity");
        }
        let file = owner.file;
        let src = &sources[file];
        let Some(body) = src.role(owner.node, "body") else {
            continue;
        };
        let mut calls = vec![];
        let mut exprs = vec![];
        let mut indirect = vec![];
        let mut links = vec![];
        let signature = Ref {
            file,
            node: src.role(owner.node, "type").expect("signature"),
        };
        let outputs = r.fields(signature, "results");
        if outputs.len() > 1 || outputs.iter().any(|(n, _)| !n.is_empty()) {
            for (i, (name, annotation)) in outputs.iter().enumerate() {
                let t = r.specialized_type(annotation.expect("result type"), &ctx);
                exprs.push(json!([loc(owner).1, i, "Returns", name, ty(sources, &t)]));
            }
        }
        // A plan only records the offset of an omitted argument. Also
        // observe the resolver's value under this particular substitution.
        if let Some(params) = src.role(signature.node, "params") {
            for field in &src.node(params).children {
                let Some(node) = src.role(*field, "default") else {
                    continue;
                };
                if let Some(value) = r.constant_value(Ref { file, node }, &ctx, None) {
                    let span = &src.node(node).span;
                    exprs.push(json!([
                        span.start,
                        span.end,
                        "Default",
                        "",
                        format!("{value:?}")
                    ]));
                }
            }
        }
        // Lifted defaults have separate parameter scopes. Query their
        // expressions under the enclosing specialization, before its body.
        let defaults = src
            .descendants(signature.node)
            .filter(|j| src.node(*j).kind == "Procedure")
            .filter_map(|j| src.role(j, "body"))
            .flat_map(|block| src.descendants(block));
        for node in defaults.chain(src.descendants(body)) {
            let n = src.node(node);
            let at = Ref { file, node };
            // A member name or argument label is not a lexical use, even
            // when the same spelling happens to be in scope.
            let label = n.parent.is_some_and(|p| {
                matches!(src.node(p).kind.as_str(), "Selector" | "FieldValue")
                    && src.role(p, "field") == Some(node)
            });
            if n.kind == "Ident" && !label {
                if let Some(id) = r.symbol(at) {
                    let s = &r.symbols[id];
                    links.push((
                        n.span.start,
                        loc(Ref {
                            node: s.name_node,
                            ..s.reference
                        }),
                    ));
                }
            }
            if matches!(
                n.kind.as_str(),
                "Binary"
                    | "Unary"
                    | "Index"
                    | "Slice"
                    | "Paren"
                    | "Compound"
                    | "Cast"
                    | "Selector"
                    | "Deref"
                    | "Ternary"
            ) {
                let t = r.specialized_type(at, &ctx);
                exprs.push(json!([
                    n.span.start,
                    n.span.end,
                    n.kind.as_str(),
                    n.op.as_str(),
                    ty(sources, &t)
                ]));
            }
            // Same-typed members can still select different storage. Check the
            // actual path returned by the resolver, separately from the type.
            if n.kind == "Selector" {
                if let (Some(base), Some(field)) = (src.role(node, "expr"), src.role(node, "field"))
                {
                    let receiver = r.specialized_type(Ref { file, node: base }, &ctx);
                    let name = src.text(field);
                    let projection = match &receiver {
                        Type::Enum(_) => Some(("Variant", name.to_string())),
                        Type::Array { .. } => Some(("Swizzle", name.to_string())),
                        _ => r
                            .member_path(&receiver, name)
                            .map(|path| ("Member", path.join("."))),
                    };
                    if let Some((kind, path)) = projection {
                        exprs.push(json!([
                            n.span.start,
                            n.span.end,
                            kind,
                            path,
                            ty(sources, &receiver)
                        ]));
                    }
                }
            }
            if n.kind != "Call" {
                continue;
            }
            let callee = src.role(node, "callee").expect("callee");
            let target = r.symbol(Ref { file, node: callee }).map(|id| {
                let s = &r.symbols[id];
                loc(Ref {
                    node: s.name_node,
                    ..s.reference
                })
            });
            let local = r.symbol(Ref { file, node: callee }).is_some_and(|id| {
                let sym = &r.symbols[id];
                sym.reference.file == file && src.ancestors(sym.name_node).any(|j| j == owner.node)
            });
            let mut plans = vec![];
            for plan in r.call_plans(at, &ctx) {
                let outputs = r.fields(plan.signature, "results");
                if outputs.len() > 1 || outputs.iter().any(|(n, _)| !n.is_empty()) {
                    for (i, (name, _)) in outputs.iter().enumerate() {
                        let t = r.specialized_result(at, i, &ctx);
                        exprs.push(json!([loc(at).1, i, "Result", name, ty(sources, &t)]));
                    }
                }
                let args = plan
                    .arguments
                    .iter()
                    .map(|g| g.iter().copied().map(loc).collect::<Vec<_>>())
                    .collect::<Vec<_>>();
                plans.push(json!([loc(plan.procedure), render(&plan.bindings), args]));
                // A call through a local names its formal signature or an
                // existing definition. It is not a new top-level declaration.
                if !local {
                    queue.push_back((plan.procedure, plan.bindings));
                }
            }
            // Type applications and conversions have no procedure to enqueue.
            // Preserve the callee symbol and contextual type in the comparison.
            if plans.is_empty() && r.denotes_type(Ref { file, node: callee }) {
                let to = r.specialized_type(at, &ctx);
                let site = target.map(|(f, p)| format!("@{f}:{p}")).unwrap_or_default();
                exprs.push(json!([
                    n.span.start,
                    n.span.end,
                    "TypeCall",
                    site,
                    ty(sources, &to)
                ]));
                continue;
            }
            let result = r.specialized_result(at, 0, &ctx);
            let event = json!([loc(at), target, plans, ty(sources, &result)]);
            if local {
                indirect.push(event);
            } else {
                calls.push(event);
            }
        }
        output.push(json!([
            loc(owner),
            render(&ctx),
            calls,
            exprs,
            links,
            indirect
        ]));
    }
    output
}
