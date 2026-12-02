//! Lexical bindings and type spelling for isolated native evaluation helpers.
//! Port of specialization.Binding/type_code and the binding-state operations;
//! execution scheduling is connected by the evaluator separately.
use crate::{
    ast::NodeId,
    digest::sha256,
    lower::unquote,
    semantics::{scope, Constant, Ref, Resolver, Type},
    values,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    path::PathBuf,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unresolved(pub String);
impl fmt::Display for Unresolved {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}
impl std::error::Error for Unresolved {}
type Result<T> = std::result::Result<T, Unresolved>;

#[derive(Clone, Debug)]
pub struct Binding {
    pub symbol: usize,
    pub typ: Type,
    pub value: Option<Value>,
    pub canonical: String,
    pub condition: String,
}
pub type Bindings = BTreeMap<(Ref, String), Binding>;
#[derive(Clone, Debug)]
pub struct EvaluatedCase {
    pub bindings: Bindings,
    pub value: Value,
    pub skipped: Option<bool>,
}
pub type Cases = BTreeMap<Ref, BTreeMap<String, EvaluatedCase>>;

/// Native generic slots are lexical symbols, including dimensions inferred
/// from a parameter type. Explicit value slots keep their annotated type.
pub fn parameters(procedure: Ref, r: &Resolver<'_>) -> Vec<(String, usize, bool)> {
    let source = &r.sources[procedure.file];
    let Some(signature) = source.role(procedure.node, "type") else {
        return vec![];
    };
    let mut slots = BTreeMap::new();
    for node in source.descendants(signature) {
        if source.node(node).kind != "PolyType" {
            continue;
        }
        let name = source.names.get(source.node(node).name).to_string();
        let at = source
            .role(procedure.node, "body")
            .unwrap_or(procedure.node);
        let Some(symbol) = r.lookup(
            Ref {
                file: procedure.file,
                node: at,
            },
            &name,
        ) else {
            continue;
        };
        let data = &r.symbols[symbol];
        let value = if let Some(annotation) = data.annotation {
            source.node(annotation).kind != "TypeidType"
        } else {
            source.node(node).parent.is_some_and(|parent| {
                source.node(parent).kind == "ArrayType" && source.role(parent, "len") == Some(node)
            })
        };
        slots.insert(name, (symbol, value));
    }
    slots
        .into_iter()
        .map(|(name, (symbol, value))| (name, symbol, value))
        .collect()
}

/// Type spelling can add helper-only imports, just like the reference's
/// evaluation_import callback. The user's project does not acquire those imports.
pub struct TypeCode {
    pub file: usize,
    pub context: Option<Ref>,
    pub allow_imports: bool,
    pub imports: BTreeMap<String, PathBuf>,
}
impl TypeCode {
    pub fn new(file: usize, context: Option<Ref>) -> Self {
        Self {
            file,
            context,
            allow_imports: false,
            imports: BTreeMap::new(),
        }
    }
    fn access(&mut self, owner: Ref, name: &str, r: &Resolver<'_>) -> Result<String> {
        let source = &r.sources[self.file];
        let target = &r.sources[owner.file];
        if owner.file != self.file && target.ancestors(owner.node)
            .find(|node| target.node(*node).kind == "Declaration")
            .is_some_and(|node| r.file_private_declaration(Ref {file:owner.file,node})) {
            return Err(Unresolved("A file-private generic type needs its original file scope.".into()));
        }
        let directory = target.path.parent().unwrap();
        if source.path.parent() == Some(directory) {
            return Ok(name.into());
        }
        for import in source.nodes.iter().filter(|node| node.kind == "Import") {
            let Ok(path) = unquote(&import.op) else {
                continue;
            };
            let resolved = if let Some((collection, suffix)) = path.split_once(':') {
                source
                    .collection_roots
                    .get(collection)
                    .map(|root| root.join(suffix))
            } else {
                source.path.parent().map(|root| root.join(&path))
            };
            if resolved
                .and_then(|path| crate::project::canonicalize(path).ok())
                .as_deref()
                != Some(directory)
            {
                continue;
            }
            let explicit = source.names.get(import.name);
            let alias = if explicit.is_empty() {
                path.rsplit(['/', ':']).next().unwrap_or("")
            } else {
                explicit
            };
            if !["_", "*"].contains(&alias) {
                let alias = format!(
                    "{}evaluation_type_import_{}",
                    source.prefix, import.span.start
                );
                self.imports.insert(alias.clone(), directory.into());
                return Ok(format!("{alias}.{name}"));
            }
        }
        if !self.allow_imports {
            return Err(Unresolved(
                "The generic type is not visible from this package.".into(),
            ));
        }
        let key = sha256(directory.to_string_lossy().as_bytes());
        let alias = format!("{}evaluation_dependency_{}", source.prefix, &key[..12]);
        self.imports.insert(alias.clone(), directory.into());
        Ok(format!("{alias}.{name}"))
    }
    pub fn render(&mut self, typ: &Type, r: &Resolver<'_>) -> Result<String> {
        if let Some(name) = typ.big_name() {
            let alias = format!("{}evaluation_big",r.sources[self.file].prefix);
            let directory = r.runtime_root().join("big");
            self.imports.insert(alias.clone(),directory);
            return Ok(format!("{alias}.{name}"));
        }
        match typ {
            Type::Function(signature, captures) => {
                let source=&r.sources[signature.file];
                if captures.is_empty() {
                    let mut node=signature.node;
                    while let Some(parent)=source.node(node).parent.filter(|p|source.node(*p).kind=="Paren") {node=parent;}
                    if let Some(declaration)=source.node(node).parent.filter(|p|source.node(*p).kind=="Declaration") {
                        let scope=scope(source,declaration);
                        if scope==NodeId(0) || self.context.is_some_and(|at|at.file==signature.file && (at.node==scope || source.ancestors(at.node).any(|owner|owner==scope))) {
                            if let Some(name)=source.group(declaration,"names").first() {return self.access(*signature,source.text(*name),r);}
                        }
                    }
                }
                let span=source.node(signature.node).span;
                let mut replacements=vec![];
                for node in std::iter::once(signature.node).chain(source.descendants(signature.node)) {
                    let ast=source.node(node);
                    if ast.kind=="ProcedureType" && source.slice(ast.span).starts_with("fn") {
                        replacements.push((crate::ast::Span::new(ast.span.start,ast.span.start+2),"proc".into()));
                    }
                    if matches!(ast.kind.as_str(),"Ident"|"PolyType") {
                        let name=source.text(node).trim_start_matches('$');
                        if let Some((_,typ))=captures.iter().find(|(n,_)|n==name) {
                            replacements.push((ast.span,self.render(typ,r)?));
                        } else if ast.kind=="Ident" && !ast.parent.is_some_and(|parent|source.node(parent).kind=="Selector" && source.role(parent,"field")==Some(node))
                            && r.denotes_type(Ref{node,..*signature}) {
                            if let Some(symbol)=r.symbol(Ref{node,..*signature}).map(|i|&r.symbols[i]).filter(|symbol|symbol.constant) {
                                replacements.push((ast.span,self.access(symbol.reference,&symbol.name,r)?));
                            }
                        }
                    }
                }
                for edit in &source.edits {
                    if span.contains(edit.span) && !replacements.iter().any(|(span,_)|span.start<edit.span.end && edit.span.start<span.end) {
                        replacements.push((edit.span,edit.text.clone()));
                    }
                }
                replacements.sort_by_key(|(span,_)|span.start);
                let mut code=String::new();let mut cursor=span.start;
                for (replace,text) in replacements {
                    if replace.start<cursor {continue;}
                    code.push_str(&source.raw[cursor..replace.start]);code.push_str(&text);cursor=replace.end;
                }
                code.push_str(&source.raw[cursor..span.end]);
                return Ok(code);
            }
            Type::Soa(elem)=>return Ok(format!("#soa[]{}",self.render(elem,r)?)),
            Type::SoaStorage(storage)=>return Ok(format!("#soa{}",self.render(storage,r)?)),
            Type::Constant(Constant::Integer(value)) => return Ok(value.to_string()),
            Type::Constant(Constant::Boolean(value)) => return Ok(value.to_string()),
            Type::Scalar { name, .. } | Type::String { name, .. } => return Ok(name.to_string()),
            Type::Matrix{elem,rows:Some(rows),columns:Some(columns),row_major}=>return Ok(format!("{}matrix[{rows},{columns}]{}",if *row_major{"#row_major "}else{""},self.render(elem,r)?)),
            Type::Array {
                elem,
                length: Some(length),
            } => return Ok(format!("[{length}]{}", self.render(elem, r)?)),
            Type::Vector{elem,length:Some(length)}=>return Ok(format!("#simd[{length}]{}",self.render(elem,r)?)),
            Type::Slice(elem) | Type::Pointer(elem) | Type::Dynamic(elem) => {
                let prefix = match typ {
                    Type::Slice(_) => "[]",
                    Type::Pointer(_) => "^",
                    _ => "[dynamic]",
                };
                return Ok(format!("{prefix}{}", self.render(elem, r)?));
            }
            _ => {}
        }
        if let Type::Anonymous(fields)=typ {
            let fields=fields.iter().map(|(name,typ)|self.render(typ,r).map(|typ|format!("{name}:{typ}"))).collect::<Result<Vec<_>>>()?;
            return Ok(format!("struct{{{}}}",fields.join(",")));
        }
        let owner = match typ {
            Type::Nominal(owner, _)
            | Type::Struct(owner)
            | Type::Record(owner, _)
            | Type::Enum(owner)
            | Type::Union(owner, _) => *owner,
            _ => return Err(Unresolved("The generic type could not be resolved.".into())),
        };
        let source = &r.sources[owner.file];
        if let Some(declaration) = source
            .node(owner.node)
            .parent
            .filter(|node| source.node(*node).kind == "Declaration")
        {
            let names = source.group(declaration, "names");
            if names.len() == 1 {
                let lexical = scope(source, declaration);
                if lexical != NodeId(0)
                    && !self.context.is_some_and(|context| {
                        context.file == owner.file
                            && (context.node == lexical
                                || r.sources[context.file]
                                    .ancestors(context.node)
                                    .any(|node| node == lexical))
                    })
                {
                    return Err(Unresolved(
                        "A local generic type needs its original lexical scope.".into(),
                    ));
                }
                let mut name = self.access(owner, source.text(names[0]), r)?;
                if let Type::Record(_, bindings) | Type::Union(_, bindings) = typ {
                    if let Some(params) = source.role(owner.node, "params") {
                        let mut args = vec![];
                        for field in &source.node(params).children {
                            for parameter in source.group(*field, "names") {
                                let parameter = source.text(*parameter).trim_start_matches('$');
                                let value = bindings
                                    .iter()
                                    .find(|(name, _)| name == parameter)
                                    .map(|(_, value)| value)
                                    .ok_or_else(|| {
                                        Unresolved("The generic type could not be resolved.".into())
                                    })?;
                                args.push(self.render(value, r)?);
                            }
                        }
                        name.push('(');
                        name.push_str(&args.join(","));
                        name.push(')');
                    }
                }
                return Ok(name);
            }
        }
        if matches!(
            source.node(owner.node).kind.as_str(),
            "StructType" | "EnumType" | "UnionType" | "BitSetType"
        ) {
            return Ok(source.text(owner.node).into());
        }
        Err(Unresolved("The generic type could not be resolved.".into()))
    }
    pub(crate) fn binding_value(&mut self, value: &Value, typ: &str, r: &Resolver<'_>) -> Result<String> {
        if let Some(target)=callback_value(value) {
            let source=&r.sources[target.file];
            let mut node=target.node;
            while let Some(parent)=source.node(node).parent.filter(|p|source.node(*p).kind=="Paren") {node=parent;}
            let scope=crate::semantics::scope(source,node);
            if scope!=NodeId(0) && !self.context.is_some_and(|at|at.file==target.file
                && (at.node==scope || source.ancestors(at.node).any(|owner|owner==scope))) {
                return Err(Unresolved("A local constant callback needs its original lexical scope.".into()));
            }
            let declaration=source.node(node).parent.filter(|p|source.node(*p).kind=="Declaration");
            let name=declaration.and_then(|d|source.group(d,"names").first()).map(|n|source.text(*n).to_owned())
                .unwrap_or_else(||format!("{}callback_value_{}",source.prefix,target.node.0));
            let access=self.access(target,&name,r)?;
            // Preserve procedure constants: an explicit cast of a caller-local
            // procedure becomes a runtime value in Odin and cannot bind $cb.
            // The declared callback parameter supplies its specialization type.
            return Ok(access);
        }
        values::expression(value,typ,&format!("{}meta",r.sources[self.file].prefix)).map_err(|e|Unresolved(e.to_string()))
    }
}

#[derive(Default)]
pub struct Specializations {
    pub bindings: Bindings,
    pub visited: BTreeSet<(Ref, String)>,
    pub running: BTreeSet<(Ref, String)>,
    pub origin: Option<Ref>,
    pub origin_bindings: Bindings,
    pub frames: Vec<(Ref, Bindings)>,
}
pub struct Saved {
    bindings: Bindings,
    origin: Option<Ref>,
    origin_bindings: Bindings,
    frames: Vec<(Ref, Bindings)>,
}
impl Specializations {
    pub fn apply(&self, r: &mut Resolver<'_>) {
        Self::apply_bindings(&self.bindings, r);
    }
    pub fn apply_bindings(bindings: &Bindings, r: &mut Resolver<'_>) {
        let mut types = BTreeMap::new();
        let mut constants = BTreeMap::new();
        for (key, binding) in bindings {
            if let Some(value) = &binding.value {
                constants.insert(key.clone(), (binding.typ.clone(), value.clone()));
            } else {
                types.insert(key.clone(), binding.typ.clone());
            }
        }
        r.set_lexical_bindings(types, constants);
    }
    pub fn relevant(&self, at: Ref, r: &Resolver<'_>) -> Bindings {
        let owners = r.sources[at.file]
            .ancestors(at.node)
            .chain(std::iter::once(at.node))
            .collect::<BTreeSet<_>>();
        self.bindings
            .iter()
            .filter(|((declaration, name), binding)| {
                let symbol = &r.symbols[binding.symbol];
                declaration.file == at.file
                    && owners.contains(&symbol.scope)
                    && r.lookup(at, name).is_some_and(|visible| {
                        let visible = &r.symbols[visible];
                        visible.reference == *declaration && visible.name == *name
                    })
            })
            .map(|(key, binding)| (key.clone(), binding.clone()))
            .collect()
    }
    pub fn key(&self, at: Ref, r: &Resolver<'_>) -> (Ref, String) {
        (at, Self::fingerprint(&self.relevant(at, r), r))
    }
    pub fn fingerprint(bindings: &Bindings, r: &Resolver<'_>) -> String {
        if bindings.is_empty() {
            return String::new();
        }
        let mut entries = bindings
            .iter()
            .map(|((declaration, name), binding)| {
                let mut context = TypeCode::new(declaration.file, None);
                let typ = context
                    .render(&binding.typ, r)
                    .map(Value::String)
                    .unwrap_or_else(|_| shape(&binding.typ, r));
                json!([
                    r.sources[declaration.file].path,
                    r.sources[declaration.file]
                        .node(declaration.node)
                        .span
                        .start,
                    name,
                    typ,
                    binding.value,
                    binding.condition
                ])
            })
            .collect::<Vec<_>>();
        entries.sort_by_key(Value::to_string);
        sha256(serde_json::to_string(&entries).unwrap().as_bytes())[..20].into()
    }
    pub fn enter(
        &mut self,
        bindings: Bindings,
        origin: Option<Ref>,
        origin_bindings: Option<Bindings>,
    ) -> Saved {
        let saved = Saved {
            bindings: std::mem::replace(&mut self.bindings, bindings),
            origin: self.origin,
            origin_bindings: self.origin_bindings.clone(),
            frames: self.frames.clone(),
        };
        if let Some(origin) = origin {
            self.origin = Some(origin);
        }
        if let Some(bindings) = origin_bindings {
            self.origin_bindings = bindings;
        }
        if let Some(origin) = origin {
            self.frames.push((origin, self.origin_bindings.clone()));
        }
        saved
    }
    pub fn restore(&mut self, saved: Saved) {
        self.bindings = saved.bindings;
        self.origin = saved.origin;
        self.origin_bindings = saved.origin_bindings;
        self.frames = saved.frames;
    }
    pub fn declarations(
        bindings: &Bindings,
        context: &mut TypeCode,
        r: &Resolver<'_>,
    ) -> Result<String> {
        let mut lines = vec![];
        for ((_, name), binding) in bindings {
            let typ = context.render(&binding.typ, r)?;
            let value = if let Some(value) = &binding.value {
                context.binding_value(value, &typ, r)?
            } else {
                typ
            };
            lines.push(format!("{name} :: {value}"));
            if let Some(target)=binding.value.as_ref().and_then(callback_value) {
                if let Some(tag)=crate::purecallbacks::callback_tag(r,&r.symbols[binding.symbol]) {
                    lines.push(format!("{tag}:struct{{callback_{}:[0]u8}}",crate::purecallbacks::identity(r,target)));
                }
            }
        }
        Ok(lines.join("\n") + "\n")
    }
    pub fn predicate(
        bindings: &Bindings,
        context: &mut TypeCode,
        r: &Resolver<'_>,
    ) -> Result<String> {
        let mut predicates = vec![];
        let meta = format!("{}meta", r.sources[context.file].prefix);
        for ((_, name), binding) in bindings {
            if let Some(target)=binding.value.as_ref().and_then(callback_value) {
                if let Some(tag)=crate::purecallbacks::callback_tag(r,&r.symbols[binding.symbol]) {
                    predicates.push(format!("{meta}.type_has_field(type_of({tag}), {})",json!(format!("callback_{}",crate::purecallbacks::identity(r,target)))));
                    continue;
                }
            }
            let typ = match context.render(&binding.typ, r) {
                Ok(typ) => typ,
                Err(error) => {
                    if binding.value.is_some() || binding.canonical.is_empty() {
                        return Err(error);
                    }
                    predicates.push(format!(
                        "({meta}.type_canonical_name({name}) == {})",
                        json!(binding.canonical)
                    ));
                    continue;
                }
            };
            let value = if let Some(value) = &binding.value {
                context.binding_value(value, &typ, r)?
            } else {
                typ
            };
            predicates.push(format!("({name} == {value})"));
        }
        Ok(predicates.join(" && "))
    }
}

pub(crate) fn callback_value(value: &Value) -> Option<Ref> {
    if value["kind"]!="procedure" {return None;}
    Some(Ref{file:value["file"].as_u64()? as usize,node:NodeId(value["node"].as_u64()? as usize)})
}
fn shape(typ: &Type, r: &Resolver<'_>) -> Value {
    let origin = |owner: &Ref| {
        json!([
            r.sources[owner.file].path,
            r.sources[owner.file].node(owner.node).span.start
        ])
    };
    match typ {
        Type::SoaStorage(storage) => json!(["soa-storage",shape(storage, r)]),
        Type::Nominal(owner, base) => json!(["nominal", origin(owner), shape(base, r)]),
        Type::Struct(owner) | Type::Enum(owner) => {
            json!(["named", origin(owner)])
        }
        Type::Record(owner, bindings) | Type::Union(owner, bindings) => json!([
            if matches!(typ, Type::Union(..)) { "union" } else { "record" },
            origin(owner),
            bindings
                .iter()
                .map(|(name, typ)| json!([name, shape(typ, r)]))
                .collect::<Vec<_>>()
        ]),
        Type::Matrix{elem,rows,columns,row_major}=>json!(["matrix",rows,columns,row_major,shape(elem,r)]),
        Type::Array { elem, length } | Type::Vector{elem,length} | Type::Fixed { elem, length } => json!([
            if matches!(typ,Type::Vector{..}){"vector"}else if matches!(typ, Type::Fixed { .. }) {
                "fixed"
            } else {
                "array"
            },
            length,
            shape(elem, r)
        ]),
        Type::Slice(elem)
        | Type::Pointer(elem)
        | Type::Dynamic(elem)
        | Type::Soa(elem)
        | Type::Set(elem) => json!([
            match typ {
                Type::Slice(_) => "slice",
                Type::Pointer(_) => "pointer",
                Type::Dynamic(_) => "dynamic",
                Type::Soa(_) => "soa",
                _ => "set",
            },
            shape(elem, r)
        ]),
        Type::Map { key, value } => json!(["map", shape(key, r), shape(value, r)]),
        Type::Anonymous(fields) => json!([
            "struct",
            fields
                .iter()
                .map(|(name, typ)| json!([name, shape(typ, r)]))
                .collect::<Vec<_>>()
        ]),
        Type::Procedure(owner) => json!(["procedure", origin(owner)]),
        Type::Function(owner, bindings) => json!(["fn", origin(owner), bindings.iter().map(|(name, typ)|json!([name, shape(typ, r)])).collect::<Vec<_>>()]),
        _ => serde_json::to_value(typ).unwrap(),
    }
}
