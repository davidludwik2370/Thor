//! Syntax-only indexes. Selected definitions still depend on the resolver's
//! current flags, constants and lexical bindings and are never cached here.
use super::*;
use std::path::PathBuf;
use crate::kind::Kind;

/// Sparse files pay only through their highest marked node, one bit per ID.
#[derive(Clone, Default)]
struct MarkedNodes(Vec<u64>);
impl MarkedNodes {
    fn contains(&self, id: NodeId) -> bool {
        self.0.get(id.0 / 64).is_some_and(|bits| bits & (1 << (id.0 % 64)) != 0)
    }
    fn insert(&mut self, id: NodeId) {
        let word = id.0 / 64;
        if self.0.len() <= word { self.0.resize(word + 1, 0); }
        self.0[word] |= 1 << (id.0 % 64);
    }
}

#[derive(Clone)]
pub(super) struct NameIndex {
    pub package_for: Vec<usize>,
    pub packages: HashMap<PathBuf, usize>,
    pub members: Vec<Vec<usize>>,
    // Inaccessible file locals are retained only for diagnostics. They
    // must not mask a package declaration, promotion, or selected import.
    pub file_locals: HashMap<String, Vec<usize>>,
    pub package_symbols: Vec<HashMap<String, Vec<usize>>>,
    pub imports: Vec<HashMap<String, Vec<String>>>,
    pub using: Vec<Vec<NodeId>>,
    pub promotions: Vec<Vec<NodeId>>,
    pub expression_names: Vec<Vec<NodeId>>,
    pub contextual_calls: Vec<Vec<NodeId>>,
    pub constant_requests: Vec<HashMap<NodeId, Vec<NodeId>>>,
    pub signatures: HashMap<Ref, std::sync::OnceLock<Arc<signaturelayout::SignatureLayout>>>,
    guarded: Vec<MarkedNodes>,
    heads: Vec<Vec<NodeId>>,
    parents: Vec<Vec<NodeId>>,
}
impl NameIndex {
    pub fn new(sources: &[Source]) -> Self {
        let mut index = Self {
            package_for: vec![],
            packages: HashMap::new(),
            members: vec![],
            file_locals: HashMap::new(),
            package_symbols: vec![],
            imports: vec![],
            using: vec![],
            promotions: vec![],
            expression_names: vec![],
            contextual_calls: vec![],
            constant_requests: vec![],
            signatures: HashMap::new(),
            guarded: vec![],
            heads: vec![],
            parents: vec![],
        };
        index.append(sources, 0);
        index
    }
    pub fn append(&mut self, sources: &[Source], start: usize) {
        for (file, source) in sources.iter().enumerate().skip(start) {
            crate::profile::count("resolver.context_candidate_scans", source.nodes.len() as u64);
            let directory = source.path.parent().unwrap_or(&source.path).to_path_buf();
            let next = self.packages.len();
            let package = *self.packages.entry(directory).or_insert(next);
            if package == self.members.len() {
                self.members.push(vec![]);
                self.package_symbols.push(HashMap::new());
            }
            self.package_for.push(package);
            self.members[package].push(file);
            let mut heads: Vec<NodeId> = Vec::with_capacity(source.nodes.len());
            let mut parents = Vec::with_capacity(source.nodes.len());
            let mut imports: HashMap<String, Vec<String>> = HashMap::new();
            let mut using = vec![];
            let mut promotions = vec![];
            let mut expression_names = vec![];
            let mut calls = vec![];
            let mut bracket_ancestors = MarkedNodes::default();
            let mut guarded = MarkedNodes::default();
            let mut constant_requests: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
            for (n, node) in source.nodes.iter().enumerate() {
                let id = NodeId(n);
                if matches!(node.kind.as_str(), "ProcedureType" | "StructType" | "UnionType") {
                    self.signatures.insert(Ref { file, node: id }, std::sync::OnceLock::new());
                }
                let parent = node.parent.map(|p| heads[p.0]).unwrap_or(NodeId(0));
                heads.push(if is_scope(source, id) { id } else { parent });
                parents.push(parent);
                if expression_name(source, id) {
                    expression_names.push(id);
                }
                if (matches!(node.kind.as_str(), "Call" | "Run" | "Comprehension")
                    || node.kind == "Binary" && node.op == "**")
                    && !source.ancestors(id).any(|owner| source.node(owner).kind == "Procedure")
                {
                    if let Some(declaration) = source.ancestors(id)
                        .find(|owner| source.node(*owner).kind == "Declaration")
                    {
                        let definition = source.node(declaration);
                        if !definition.mutable && !definition.immutable
                            && source.group(declaration, "values").iter().any(|value|
                                source.node(*value).span.contains(node.span))
                        {
                            constant_requests.entry(declaration).or_default().push(id);
                        }
                    }
                }
                if matches!(node.kind, Kind::When | Kind::CompileSwitch) && !guarded.contains(id) {
                    for child in source.descendants(id) { guarded.insert(child); }
                }
                if matches!(node.kind, Kind::Call) {
                    calls.push(id);
                } else if matches!(node.kind, Kind::Compound) && node.spans.get("open")
                    .is_some_and(|span| source.slice(*span) == "[") {
                    // Each ancestor is marked at most once even for nested calls/literals.
                    for owner in std::iter::once(id).chain(source.ancestors(id)) {
                        if bracket_ancestors.contains(owner) { break; }
                        bracket_ancestors.insert(owner);
                    }
                }
                if node.kind == "Using" {
                    using.push(id);
                    promotions.push(id);
                } else if matches!(node.kind.as_str(), "Declaration" | "Field")
                    && node.data["using_field"] == true
                {
                    promotions.push(id);
                }
                if node.kind == "Import" {
                    if let Ok(path) = crate::lower::unquote(&node.op) {
                        let explicit = source.names.get(node.name);
                        let namespace = if explicit.is_empty() {
                            source.import_basename(&path)
                        } else {
                            explicit
                        };
                        imports.entry(namespace.into()).or_default().push(path);
                    }
                }
            }
            self.heads.push(heads);
            self.parents.push(parents);
            self.imports.push(imports);
            self.using.push(using);
            self.promotions.push(promotions);
            self.expression_names.push(expression_names);
            if bracket_ancestors.0.is_empty() {
                calls.clear();
            } else {
                calls.retain(|&id| source.group(id, "args").iter().any(|&arg| bracket_ancestors.contains(arg)));
            }
            calls.shrink_to_fit();
            self.contextual_calls.push(calls);
            self.guarded.push(guarded);
            self.constant_requests.push(constant_requests);
        }
    }
    pub fn has_conditional_ancestor(&self, reference: Ref) -> bool {
        self.guarded[reference.file].contains(reference.node)
    }
    pub fn scopes(&self, reference: Ref) -> impl Iterator<Item = NodeId> + '_ {
        std::iter::successors(
            Some(self.heads[reference.file][reference.node.0]),
            move |id| (id.0 != 0).then(|| self.parents[reference.file][id.0]),
        )
    }
}

impl Resolver<'_> {
    pub(crate) fn declaration_evaluations(&self, declaration: Ref) -> Vec<Ref> {
        self.index.constant_requests[declaration.file].get(&declaration.node)
            .into_iter().flatten().map(|node| Ref { file: declaration.file, node: *node }).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn source(path: &str) -> Source {
        Source::from_frontend(path.into(), "take([1])".into(), json!({
            "nodes":[
                {"kind":"File","start":0,"end":9,"parent":-1},
                {"kind":"Call","start":0,"end":9,"parent":0,"roles":{"callee":[0,4]},"lists":{"args":[[5,8]]}},
                {"kind":"Ident","start":0,"end":4,"parent":1},
                {"kind":"Compound","start":5,"end":8,"parent":1,"roles":{"open":[5,6]}},
                {"kind":"Literal","start":6,"end":7,"parent":3}
            ],"features":[],"edits":[],"selections":[]
        }), true).unwrap()
    }

    #[test]
    fn lexical_frames_match_parent_walk_after_extension_and_cache_restore() {
        let mut nodes = vec![json!({"kind":"File","start":0,"end":1,"parent":-1})];
        let tags = ["When", "CompileSwitch", "ForeignBlock", "Switch", "TypeSwitch",
            "Range", "If", "For", "Procedure", "StructType", "UnionType", "ProcedureType", "Call"];
        for tag in tags {
            let i = nodes.len();
            for (kind, parent) in [(tag, 0), ("Block", i), ("Case", i+1), ("Block", i+2),
                ("Ident", i+3), ("Ident", i+1), ("Block", i), ("Ident", i+6)] {
                nodes.push(json!({"kind":kind,"start":0,"end":1,"parent":parent}));
            }
        }
        let cold = Source::from_frontend("/project/second.thor".into(), "x".into(),
            json!({"nodes":nodes,"features":[],"edits":[],"selections":[]}), true).unwrap();
        let bytes = crate::ast::cache::write(&cold, b"scopes");
        let warm = crate::ast::cache::read(cold.path.clone(), cold.raw.clone(), true, b"scopes", &bytes).unwrap();
        for restored in [cold, warm] {
            let sources = [source("/project/first.thor"), restored];
            let mut index = NameIndex::new(&sources[..1]);
            index.append(&sources, 1);
            let tree = &sources[1];
            for i in 0..tree.nodes.len() {
                let node = NodeId(i);
                let expected = std::iter::once(node).chain(tree.ancestors(node)).filter(|id| {
                    let n = tree.node(*id);
                    let parent = n.parent.map(|p| tree.node(p));
                    match n.kind.as_str() {
                        "Block" => !matches!(parent.map(|p| p.kind.as_str()),
                            Some("CompileSwitch" | "When" | "ForeignBlock")),
                        "Case" => !parent.and_then(|p| p.parent)
                            .is_some_and(|g| tree.node(g).kind == "CompileSwitch"),
                        "File" | "Procedure" | "ProcedureType" | "StructType" | "UnionType" | "For" |
                        "If" | "Range" | "Switch" | "TypeSwitch" => true,
                        _ => false,
                    }
                }).collect::<Vec<_>>();
                let actual = index.scopes(Ref { file: 1, node }).collect::<Vec<_>>();
                assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    fn conditional_index_matches_ancestor_walk_across_words_and_siblings() {
        let mut nodes = vec![json!({"kind":"File","start":0,"end":1,"parent":-1})];
        for i in 1..162 {
            let kind = match i { 3 | 71 => "When", 66 | 120 => "CompileSwitch", _ => "Block" };
            let parent = if matches!(i, 1 | 70 | 119 | 157) { 0 } else { i-1 };
            nodes.push(json!({"kind":kind,"start":0,"end":1,"parent":parent}));
        }
        let source = Source::from_frontend("/project/main.thor".into(), "x".into(),
            json!({"nodes":nodes,"features":[],"edits":[],"selections":[]}), true).unwrap();
        let index = NameIndex::new(std::slice::from_ref(&source));
        for i in 0..source.nodes.len() {
            let node = NodeId(i);
            let expected = source.ancestors(node).any(|a|
                matches!(source.node(a).kind, Kind::When | Kind::CompileSwitch));
            assert_eq!(index.has_conditional_ancestor(Ref { file: 0, node }), expected);
        }
    }

    #[test]
    fn a_bracket_literal_in_the_callee_does_not_contextualize_outer_arguments() {
        let source = Source::from_frontend("/project/main.thor".into(), "f([1])(g(2))".into(),
            json!({"features":[],"edits":[],"selections":[],"nodes":[
                {"kind":"File","start":0,"end":12,"parent":-1},
                {"kind":"Call","start":0,"end":12,"parent":0,"roles":{"callee":[0,6]},"lists":{"args":[[7,11]]}},
                {"kind":"Call","start":0,"end":6,"parent":1,"roles":{"callee":[0,1]},"lists":{"args":[[2,5]]}},
                {"kind":"Ident","start":0,"end":1,"parent":2},
                {"kind":"Compound","start":2,"end":5,"parent":2,"roles":{"open":[2,3]}},
                {"kind":"Literal","start":3,"end":4,"parent":4},
                {"kind":"Call","start":7,"end":11,"parent":1,"roles":{"callee":[7,8]},"lists":{"args":[[9,10]]}},
                {"kind":"Ident","start":7,"end":8,"parent":6},
                {"kind":"Literal","start":9,"end":10,"parent":6}
            ]}), true).unwrap();
        let index = NameIndex::new(std::slice::from_ref(&source));
        assert_eq!(index.contextual_calls[0], vec![NodeId(2)]);
    }

    #[test]
    fn contextual_candidates_survive_resets_and_extend_with_new_syntax() {
        let mut sources = vec![source("/project/main.thor")];
        let mut resolver = Resolver::new(&sources);
        if resolver.index.contextual_calls != vec![vec![NodeId(1)]] {
            panic!("contextual array call was omitted");
        }
        resolver.set_evaluations(BTreeMap::new());
        let index = resolver.syntax_index();
        drop(resolver);
        sources.push(source("/dependency/lib.thor"));
        let extended = Resolver::extend_index(&sources, &[], index, 1);
        if extended.index.contextual_calls != vec![vec![NodeId(1)], vec![NodeId(1)]] {
            panic!("syntax extension changed contextual call candidates");
        }
    }
}

fn expression_name(s: &Source, node: NodeId) -> bool {
    let n = s.node(node);
    if n.kind != "Ident" {
        return false;
    }
    if let Some(parent) = n.parent {
        let p = s.node(parent);
        if s.role(parent,"label")==Some(node){return false;}
        if matches!(
            p.kind.as_str(),
            "Declaration" | "Field" | "Range" | "TypeSwitch"
        ) && s.group(parent, "names").contains(&node)
        {
            return false;
        }
        if matches!(p.kind.as_str(), "Selector" | "FieldValue")
            && s.role(parent, "field") == Some(node)
        {
            return false;
        }
        if matches!(
            p.kind.as_str(),
            "ImplicitSelector" | "EnumType" | "PolyType"
        ) {
            return false;
        }
    }
    true
}
