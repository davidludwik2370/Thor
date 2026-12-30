//! Reference-order readiness and lazy execution scheduling. Generic caller
//! frames are connected separately; an unbound request is never run eagerly.
use super::*;
use crate::specialization::{Binding, Bindings, Cases, EvaluatedCase, Specializations};
use crate::{project::Project, semantics::Substitutions};
use serde_json::Value;
use std::time::Duration;
#[path = "evaluationcall.rs"]
mod call;
#[path = "evaluationpolicy.rs"]
mod policy;
#[path = "evaluationinteger.rs"]
mod integer;
#[path = "evaluationprepared.rs"]
mod prepared;
#[path = "evaluationscalar.rs"]
mod scalar;
#[path = "evaluationbatch.rs"]
mod batch;
#[path = "evaluationspecialize.rs"]
mod specialize;

// A default is the fallback regardless of its position in the source.
// Preserve the original indices for helper requests and their cache keys.
fn ordered_cases(cases: &Value) -> impl Iterator<Item = (usize, &Value)> {
    let indexed = cases.as_array().into_iter().flatten().enumerate();
    let fallback = |case: &Value| case["matches"].as_array().is_some_and(Vec::is_empty);
    indexed.clone().filter(move |(_, case)| !fallback(case))
        .chain(indexed.filter(move |(_, case)| fallback(case)))
}

#[derive(Clone, Copy, PartialEq)]
enum CaseDemand {
    // Ordinary calls and compile-time switches require a decided prefix.
    Strict,
    // Explicit requests survive an unresolved runtime prefix.
    Required,
    Conditional,
    // Only the truth is known. The selector must still run at runtime.
    RuntimeBool(bool),
}

enum CaseDecision {
    Unknown,
    // Demand for a request in the condition list itself.
    Operand(bool),
    // A request in a result arm depends on the entire case.
    Selected(bool),
}

pub struct Scheduler<'p> {
    project: &'p Project,
    resolver: Resolver<'p>,
    pub results: BTreeMap<Ref, Value>,
    pub skipped: BTreeSet<Ref>,
    pub unchecked: BTreeSet<Ref>,
    pub inactive: BTreeSet<Ref>,
    pub cases: Cases,
    specializations: Specializations,
    specialized_skips: BTreeSet<(Ref, String)>,
    specialized_unchecked: BTreeSet<(Ref, String)>,
    busy: BTreeSet<(Ref, String)>,
    guard_busy: BTreeSet<(Ref, String)>,
    explicit_arguments: usize,
    has_pure: bool,
    policy_types: std::collections::HashMap<Type,bool>,
    callback_result_types: std::collections::HashMap<Type,bool>,
    policy_calls: BTreeMap<(Ref,String),bool>,
    has_runtime: bool,
    runtime_barriers: BTreeMap<(Ref,String),bool>,
    schedule_generics: bool,
    work_sources: Option<BTreeSet<usize>>,
    timeout: Duration,
    cache: std::cell::RefCell<crate::evaluationcache::EvaluationCache>,
    execution_records: BTreeMap<Ref, scalar::ExecutionRecord>,
    failed_scalar_targets: BTreeMap<Ref, String>,
    prepared_inputs: std::cell::OnceCell<prepared::PreparedInputs>,
    batch_failed: bool,
    pub scalar_witnesses: BTreeMap<Ref, String>,
}
impl<'p> Scheduler<'p> {
    pub(crate) fn retain_resolver(mut self) {
        // Generic evaluator frames are transient, not the enclosing project's
        // lexical environment. Keep ordinary lowering independent of the last
        // specialization visited by the scheduler.
        self.resolver.set_lexical_bindings(BTreeMap::new(), BTreeMap::new());
        self.project.retain_resolver(self.resolver);
    }
    pub fn new(project: &'p Project, timeout: Duration) -> Self {
        let mut resolver = project.resolver();
        resolver.prepare_contexts();
        crate::lower::prime_logical_constants(&mut resolver);
        let cache_directory = project
            .frontend
            .cache_dir
            .clone()
            .or_else(|| project.options.cache.clone())
            .unwrap_or_else(|| {
                let entry = &project.options.entry;
                if entry.is_file() {
                    entry.parent().unwrap().join(".thor-cache")
                } else {
                    entry.join(".thor-cache")
                }
            });
        let mut cache = crate::evaluationcache::EvaluationCache::new(&cache_directory, !project.options.no_cache);
        cache.toolchain_probe = project.frontend.toolchain_probe.clone();
        let mut this = Self {
            project,
            resolver,
            results: BTreeMap::new(),
            skipped: BTreeSet::new(),
            unchecked: BTreeSet::new(),
            inactive: BTreeSet::new(),
            cases: Cases::new(),
            specializations: Specializations::default(),
            specialized_skips: BTreeSet::new(),
            specialized_unchecked: BTreeSet::new(),
            busy: BTreeSet::new(),
            guard_busy: BTreeSet::new(),
            explicit_arguments: 0,
            policy_types: Default::default(),
            callback_result_types: Default::default(),
            policy_calls: Default::default(),
            has_pure: project
                .sources
                .iter()
                .any(|source| source.nodes.iter().any(|node| node.data["pure"] == true)),
            has_runtime: project.sources.iter().any(|s|s.info["features"].as_array().is_some_and(|features|features.iter().any(|f|f["kind"]=="Runtime"))),
            runtime_barriers: BTreeMap::new(),
            schedule_generics: false,
            work_sources: None,
            timeout,
            cache: std::cell::RefCell::new(cache),
            execution_records: BTreeMap::new(),
            failed_scalar_targets: BTreeMap::new(),
            prepared_inputs: std::cell::OnceCell::new(),
            batch_failed: false,
            scalar_witnesses: BTreeMap::new(),
        };
        this.prepare_work_sources();
        this
    }
    pub fn cache_report(&self) -> Value {
        let cache = self.cache.borrow();
        serde_json::json!({"stats":cache.stats,"prepared_hits":cache.prepared_hits,"scalar_reused":self.scalar_witnesses.len()})
    }
    fn prepare_work_sources(&mut self) {
        self.schedule_generics = self.has_pure || self.project.options.comptime.aggressive();
        if self.schedule_generics {
            return;
        }
        let mut sources = BTreeSet::new();
        for (file, source) in self.project.sources.iter().enumerate() {
            for (index, ast) in source.nodes.iter().enumerate() {
                let node = Ref {
                    file,
                    node: NodeId(index),
                };
                let request = ast.kind == "Run"
                    || self.numeric_power(node)
                    || ast.kind == "Comprehension" && self.constant_context(node)
                    || ast.kind == "Call"
                        && crate::extremaplan::plan(&self.resolver, node).is_some()
                        && self.constant_context(node);
                if !request {
                    continue;
                }
                sources.insert(file);
                if source.ancestors(node.node).any(|owner| {
                    let kind = source.node(owner).kind.as_str();
                    kind == "Procedure"
                        && !crate::specialization::parameters(
                            Ref { file, node: owner },
                            &self.resolver,
                        )
                        .is_empty()
                        || kind == "StructType"
                            && source
                                .role(owner, "params")
                                .is_some_and(|params| !source.node(params).children.is_empty())
                }) {
                    self.schedule_generics = true;
                }
            }
        }
        if !self.schedule_generics {
            self.work_sources = Some(sources);
        }
    }
    fn source(&self, node: Ref) -> &'p crate::ast::Source {
        &self.project.sources[node.file]
    }
    fn kind(&self, node: Ref) -> &str {
        self.source(node).node(node.node).kind.as_str()
    }
    fn role(&self, node: Ref, name: &str) -> Option<Ref> {
        self.source(node).role(node.node, name).map(|id| Ref {
            file: node.file,
            node: id,
        })
    }
    fn group(&self, node: Ref, name: &str) -> Vec<Ref> {
        self.source(node)
            .group(node.node, name)
            .iter()
            .map(|id| Ref {
                file: node.file,
                node: *id,
            })
            .collect()
    }
    fn children(&self, node: Ref) -> Vec<Ref> {
        std::iter::once(node.node)
            .chain(self.source(node).descendants(node.node))
            .map(|id| Ref {
                file: node.file,
                node: id,
            })
            .collect()
    }
    fn fail(&self, node: Ref, message: impl Into<String>) -> Error {
        Error::at(
            self.source(node),
            self.source(node).node(node.node).span,
            message,
        )
    }
    fn call(&self, node: Ref) -> Ref {
        if self.kind(node) == "Run" {
            self.role(node, "expr").unwrap_or(node)
        } else {
            node
        }
    }
    fn builtin(&mut self, node: Ref) -> Option<String> {
        crate::purity::builtin_call(&mut self.resolver, node)
    }
    fn type_query(&mut self, node: Ref) -> bool {
        if crate::resulttypes::is_query(&self.resolver,node) {return true;}
        if self.kind(node) != "Call"
            || !self.builtin(node).is_some_and(|name| {
                ["type_of", "size_of", "align_of", "offset_of"].contains(&name.as_str())
            })
        {
            return false;
        }
        let args = self.group(node, "args");
        if args.len()
            != if self.builtin(node).as_deref() == Some("offset_of") {
                2
            } else {
                1
            }
        {
            return false;
        }
        let typ = self
            .resolver
            .specialized_type(args[0], &Substitutions::new());
        if typ.is_unknown() {
            return false;
        }
        TypeCode::new(node.file, Some(node))
            .render(&typ, &self.resolver)
            .is_ok()
    }
    fn queried(&mut self, node: Ref) -> bool {
        self.source(node).ancestors(node.node).any(|id| {
            if crate::resulttypes::is_query(&self.resolver,Ref{file:node.file,node:id}) {return true;}
            self.kind(Ref {
                file: node.file,
                node: id,
            }) == "Call"
                && self
                    .builtin(Ref {
                        file: node.file,
                        node: id,
                    })
                    .is_some_and(|name| {
                        ["type_of", "size_of", "align_of", "offset_of"].contains(&name.as_str())
                    })
        })
    }
    fn unbound_generic(&self, node: Ref) -> bool {
        self.source(node).ancestors(node.node).any(|owner| {
            self.source(node).node(owner).kind == "Procedure"
                && crate::specialization::parameters(
                    Ref {
                        file: node.file,
                        node: owner,
                    },
                    &self.resolver,
                )
                .iter()
                .any(|(name, index, _)| {
                    !self
                        .specializations
                        .bindings
                        .contains_key(&(self.resolver.symbols[*index].reference, name.clone()))
                })
        })
    }
    fn key(&self, node: Ref) -> (Ref, String) {
        self.specializations.key(node, &self.resolver)
    }
    fn value(&self, node: Ref) -> Option<&Value> {
        let (_, key) = self.key(node);
        if key.is_empty() {
            self.results.get(&node)
        } else {
            self.cases
                .get(&node)?
                .get(&key)
                .filter(|case| case.skipped.is_none())
                .map(|case| &case.value)
        }
    }
    fn is_skipped(&self, node: Ref) -> bool {
        let key = self.key(node);
        if key.1.is_empty() {
            self.skipped.contains(&node)
        } else {
            self.specialized_skips.contains(&key)
        }
    }
    fn skip(&mut self, node: Ref, inactive: bool) {
        let key = self.key(node);
        if key.1.is_empty() {
            self.skipped.insert(node);
            if inactive {
                self.inactive.insert(node);
            }
        } else {
            self.specialized_skips.insert(key.clone());
            if inactive {
                // A helper must see that this binding was processed even when
                // an inactive native when arm needs neither a value nor a type.
                let unchecked = self.specialized_unchecked.contains(&key);
                let mut bindings = self.specializations.relevant(node, &self.resolver);
                for binding in bindings
                    .values_mut()
                    .filter(|binding| !unchecked && binding.value.is_none() && binding.canonical.is_empty())
                {
                    let mut names = TypeCode::new(node.file, Some(node));
                    if names.render(&binding.typ, &self.resolver).is_err() {
                        // An inactive runtime branch still needs its native
                        // result type. Probe its local type even though no
                        // helper execution supplied an initial identity.
                        binding.canonical = "__thor_unresolved_native_type__".into();
                    }
                }
                self.cases.entry(node).or_default().insert(
                    key.1.clone(),
                    EvaluatedCase {
                        bindings,
                        value: Value::Null,
                        skipped: Some(unchecked),
                    },
                );
            }
        }
    }
    fn mark_unchecked(&mut self, node: Ref) {
        let key = self.key(node);
        if key.1.is_empty() {
            self.unchecked.insert(node);
        } else {
            self.specialized_unchecked.insert(key);
        }
    }
    pub fn constant_context(&mut self, node: Ref) -> bool {
        let source = self.source(node);
        let mut child = node.node;
        for parent in source.ancestors(node.node) {
            let ast = source.node(parent);
            let role = |name| source.role(parent, name);
            match ast.kind.as_str() {
                "Run" => return true,
                "Procedure" => return Some(child) != role("body"),
                "Declaration" => {
                    if Some(child) == role("type") {
                        return true;
                    }
                    if source.group(parent, "values").contains(&child) {
                        return !ast.mutable && !ast.immutable;
                    }
                }
                "ArrayType" if Some(child) == role("len") => return true,
                "StructType" | "UnionType" | "ProcedureType" | "EnumType" | "BitSetType" => {
                    return true
                }
                "When" | "WhenExpr" | "CompileSwitch" | "CompileSwitchExpr" => {
                    if Some(child) == role("cond") || Some(child) == role("selector") {
                        return true;
                    }
                    if ast.data["cases"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .flat_map(|case| case["matches"].as_array().into_iter().flatten())
                        .filter_map(Span::from_wire)
                        .any(|span| span.contains(source.node(node.node).span))
                    {
                        return true;
                    }
                }
                "Call" => {
                    let call = Ref {
                        file: node.file,
                        node: parent,
                    };
                    if self
                        .builtin(call)
                        .is_some_and(|name| ["#assert", "#config"].contains(&name.as_str()))
                    {
                        return true;
                    }
                    if let [plan] = self
                        .resolver
                        .call_plans(call, &Substitutions::new())
                        .as_slice()
                    {
                        for (name, annotation) in self.resolver.fields(plan.signature, "params") {
                            let field = annotation.and_then(|annotation| {
                                self.source(annotation)
                                    .node(annotation.node)
                                    .parent
                                    .map(|id| Ref {
                                        file: annotation.file,
                                        node: id,
                                    })
                            });
                            if let Some(field) = field.filter(|field| {
                                self.group(*field, "names")
                                    .iter()
                                    .any(|name| self.kind(*name) == "PolyType")
                            }) {
                                let arguments = &plan.arguments;
                                let index = self
                                    .resolver
                                    .fields(plan.signature, "params")
                                    .iter()
                                    .position(|(candidate, _)| *candidate == name)
                                    .unwrap_or(arguments.len());
                                if arguments.get(index).is_some_and(|args| {
                                    args.iter().any(|arg| {
                                        arg.file == node.file
                                            && source
                                                .node(arg.node)
                                                .span
                                                .contains(source.node(child).span)
                                    })
                                }) {
                                    let _ = field;
                                    return true;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            child = parent;
        }
        false
    }
    fn numeric_power(&mut self,node:Ref)->bool{
        let source=self.source(node);
        if !source.thor||self.kind(node)!="Binary"||source.node(node.node).op!="**"{return false;}
        // A pair of contextual literals has no standalone type. Let its
        // enclosing typed call/return/assignment supply context; an enclosing
        // fn/#run still evaluates the operation in compile-time scratch storage.
        if source.value_annotation(node.node).is_none()
            && ["left","right"].iter().all(|role|source.role(node.node,role).is_some_and(|id|self.resolver.type_of(Ref{file:node.file,node:id}).is_unknown()))
            && source.descendants(node.node).any(|id|source.node(id).kind=="Compound" && source.role(id,"type").is_none())
        { return false; }
        let record=["left","right"].iter().any(|role|source.role(node.node,role).is_some_and(|id|self.resolver.type_of(Ref{file:node.file,node:id}).record_like()))
            || source.value_annotation(node.node).is_some_and(|id|self.resolver.type_of(Ref{file:node.file,node:id}).record_like());
        if !record && self.resolver.logical_enabled(node.file){
            if self.resolver.logical_operator(node,None){return false;}
            for ancestor in source.ancestors(node.node){
                let at=Ref{file:node.file,node:ancestor};let n=source.node(ancestor);
                if n.kind=="Call"{if let Some(callee)=source.role(ancestor,"callee").map(|node|Ref{file:at.file,node}){if self.resolver.denotes_type(callee)&&self.resolver.type_of(callee).big_name().is_some(){return false;}}}
                if n.kind=="Declaration"&&source.role(ancestor,"type").is_some_and(|node|self.resolver.type_of(Ref{file:at.file,node}).big_name().is_some()){return false;}
                if n.kind=="Binary"&&self.resolver.logical_operator(at,None){return false;}
            }
        }
        true
    }
    pub fn automatic(&mut self, node: Ref) -> bool {
        let policy=self.project.options.comptime;
        if policy==crate::comptime::Mode::Required && !self.constant_context(node) {return false;}
        if !policy.overrides_runtime() && self.source(node).ancestors(node.node).take_while(|id| self.source(node).node(*id).kind != "Procedure")
            .any(|id| self.source(node).node(id).kind == "Runtime") { return false; }
        if self.kind(node) == "Comprehension" {
            return self.constant_context(node) && !self.queried(node);
        }
        if self.kind(node) == "Binary" && self.source(node).node(node.node).op == "**" {
            return self.numeric_power(node)&&!self.queried(node);
        }
        if self.kind(node) != "Call"
            || self
                .source(node)
                .node(node.node)
                .parent
                .is_some_and(|id| self.source(node).node(id).kind == "Run")
            || self.queried(node)
        {
            return false;
        }
        if crate::extremaplan::plan(&self.resolver, node).is_some() {
            return self.constant_context(node)
                && !self
                    .source(node)
                    .node(node.node)
                    .parent
                    .is_some_and(|parent| {
                        self.source(node).node(parent).kind == "Declaration"
                            && self.source(node).group(parent, "names").len() > 1
                    });
        }
        if self
            .project
            .options
            .flags
            .iter()
            .any(|flag| flag == "-debug")
            && !self.constant_context(node)
            && !policy.aggressive()
        {
            return false;
        }
        if !self.has_pure && !policy.aggressive() {
            return false;
        }
        // A parameter's fn default does not make the runtime callback a
        // direct call: an ordinary caller can override it. Explicit #run
        // retains its own eligibility diagnostic; optional folding must defer.
        if self.role(node,"callee").is_some_and(|callee|self.resolver.symbol(callee).is_some_and(|index|{
            let symbol=&self.resolver.symbols[index];
            !symbol.constant || symbol.immutable || symbol.parameter || symbol.result
        })) {return false;}
        let plans = self.resolver.call_plans(node, &Substitutions::new());
        if let [plan] = plans.as_slice() {
            if !policy.overrides_runtime() && self.has_runtime && self.runtime_barrier(plan.procedure,&plan.bindings) {return false;}
            let pure=self.source(plan.procedure).node(plan.procedure.node).data["pure"] == true;
            // Preserve normal mode's early rejection before signature work.
            if !pure && !policy.aggressive() {return false;}
            if pure {
                let typ=self.resolver.type_of(node);
                if self.callback_result(&typ) {return false;}
            }
            self.resolver.fields(plan.signature, "results").len() == 1
                && (pure || self.ordinary_eligible(node))
        } else {
            false
        }
    }
    fn runtime_barrier(&mut self, procedure:Ref, bindings:&Substitutions)->bool {
        let key=(procedure,format!("{}:{bindings:?}",self.key(procedure).1));
        if let Some(value)=self.runtime_barriers.get(&key) {return *value;}
        let mut pending=vec![(procedure,bindings.clone())];
        let mut visited=std::collections::HashSet::new();
        while let Some((proc,bindings))=pending.pop() {
            if !visited.insert((proc,bindings.clone())) {continue;}
            // Growing recursive specializations cannot prove absence of a
            // barrier. Keep the ordinary runtime path; explicit #run still
            // performs native checking of the selected specialization.
            if visited.len()>128 {self.runtime_barriers.insert(key,true);return true;}
            let nodes=self.source(proc).descendants(proc.node).collect::<Vec<_>>();
            for node in nodes {
                let at=Ref{file:proc.file,node};
                if !self.resolver.active_definition(at) {continue;}
                if self.source(proc).ancestors(node).find(|id|self.source(proc).node(*id).kind=="Procedure")!=Some(proc.node) {continue;}
                let conditions=self.source(proc).ancestors(node).filter(|id|self.source(proc).node(*id).kind=="When").collect::<Vec<_>>();
                let inactive=conditions.into_iter().any(|owner| {
                    let Some(cond)=self.source(proc).role(owner,"cond") else{return false;};
                    let Some(selected)=self.resolver.context_condition(Ref{file:proc.file,node:cond},&bindings) else{return false;};
                    let arm=self.source(proc).role(owner,if selected {"body"}else{"else"});
                    !arm.is_some_and(|arm|self.source(proc).node(arm).span.contains(self.source(proc).node(node).span))
                });
                if inactive {continue;}
                if self.kind(at)=="Runtime" {self.runtime_barriers.insert(key,true);return true;}
                if self.kind(at)=="Call" {
                    let plans=self.resolver.call_plans(at,&bindings);
                    if plans.is_empty() {
                        if let Some(callee)=self.role(at,"callee") {
                            pending.extend(self.resolver.candidates(callee).into_iter().filter(|p| !self.resolver.sources[p.file].shared_native).map(|p|(p,bindings.clone())));
                        }
                    }else {
                        pending.extend(plans.into_iter().filter(|p| !self.resolver.sources[p.procedure.file].shared_native).map(|p|(p.procedure,p.bindings)));
                    }
                }
            }
        }
        self.runtime_barriers.insert(key,false);
        false
    }
    pub fn known(&mut self, node: Ref) -> Result<bool> {
        self.known_seen(node, &mut BTreeSet::new())
    }
    fn known_seen(&mut self, node: Ref, seen: &mut BTreeSet<Ref>) -> Result<bool> {
        self.known_in(false, node, seen)
    }
    fn known_in(&mut self, type_only: bool, node: Ref, seen: &mut BTreeSet<Ref>) -> Result<bool> {
        if !seen.insert(node) {
            return Ok(false);
        }
        if self.value(node).is_some() {
            return Ok(true);
        }
        if self.busy.contains(&self.key(node)) {
            return Err(self.fail(node, "Cyclic #run or automatic fn constant dependency."));
        }
        let source = self.source(node);
        let ast = source.node(node.node);
        let text = source.text(node.node);
        if ast.kind == "Runtime" {
            return if self.project.options.comptime.overrides_runtime() {
                self.role(node,"expr").map(|inner|self.known_in(type_only, inner,seen)).unwrap_or(Ok(false))
            } else {Ok(false)};
        }
        if ast.kind == "Run" {
            // Each nested marker is checked separately by the source walk.
            if type_only { return Ok(true); }
            self.evaluate(node)?;
            return Ok(self.value(node).is_some());
        }
        if ast.kind == "Comprehension" {
            return if type_only { Ok(self.constant_context(node)) } else if self.constant_context(node) {
                Ok(self.evaluate(node)?.is_some())
            } else {
                Ok(false)
            };
        }
        if ast.kind == "Directive" {
            return Ok(!["file", "directory", "line"].contains(&source.names.get(ast.name)));
        }
        if ["Literal", "ImplicitSelector"].contains(&ast.kind.as_str())
            || ["true", "false", "nil"].contains(&text)
        {
            return Ok(true);
        }
        if self.type_query(node) {
            return Ok(true);
        }
        if let Some(index) = self.resolver.symbol(node) {
            let symbol = &self.resolver.symbols[index];
            if self
                .specializations
                .bindings
                .contains_key(&(symbol.reference, symbol.name.clone()))
            {
                return Ok(true);
            }
        }
        if self.resolver.denotes_type(node) {
            return Ok(!self.children(node).iter().any(|child| {
                self.kind(*child) == "PolyType"
                    || self.resolver.symbol(*child).is_some_and(|index| {
                        let symbol = &self.resolver.symbols[index];
                        symbol.parameter
                            && ["Field", "PolyType", "Range", "TypeSwitch"].contains(
                                &self
                                    .source(symbol.reference)
                                    .node(symbol.reference.node)
                                    .kind
                                    .as_str(),
                            )
                    })
            }));
        }
        match ast.kind.as_str() {
            "Ident" | "Selector" => {
                if ast.kind == "Selector" {
                    let typ = self.resolver.specialized_type(node, &Substitutions::new());
                    if matches!(
                        self.resolver
                            .constant_value(node, &Substitutions::new(), Some(&typ)),
                        Some(crate::semantics::Constant::Enum(..))
                    ) {
                        return Ok(true);
                    }
                }
                if let Some(index) = self.resolver.symbol(node) {
                    let symbol = self.resolver.symbols[index].clone();
                    if !symbol.constant
                        || symbol.immutable
                        || symbol.parameter
                        || symbol.result
                        || ["Field", "Range", "TypeSwitch"].contains(&self.kind(symbol.reference))
                    {
                        return Ok(false);
                    }
                    return symbol
                        .value
                        .map(|id| {
                            self.known_in(type_only,
                                Ref {
                                    file: symbol.reference.file,
                                    node: id,
                                },
                                seen,
                            )
                        })
                        .unwrap_or(Ok(true));
                }
                if ast.kind == "Ident" {
                    return Ok(text.starts_with("ODIN_") && text != "ODIN_BUILD_PROJECT_NAME");
                }
            }
            "Procedure" | "ProcedureGroup" => return Ok(true),
            "Call" => {
                let callee = self.role(node, "callee").unwrap_or(node);
                let mut args = self.group(node, "args");
                let builtin = self.builtin(node);
                if self.explicit_allocator(node) {
                    return Ok(false);
                }
                let library = approved_library(&self.resolver, callee);
                if library
                    .as_ref()
                    .is_some_and(|(path, _)| path == "thor:format")
                {
                    if let Some(arg) = args.first().copied() {
                        let arg = if self.kind(arg) == "FieldValue" {
                            self.role(arg, "value").unwrap_or(arg)
                        } else {
                            arg
                        };
                        let typ = self.resolver.type_of(arg);
                        if !matches!(
                            typ,
                            Type::Scalar { .. } | Type::Enum(_) | Type::String { .. } | Type::BigInteger | Type::BigRational
                        ) {
                            return Ok(false);
                        }
                    }
                }
                if builtin.as_deref() == Some("make") {
                    let typ = args
                        .first()
                        .map(|arg| self.resolver.specialized_type(*arg, &Substitutions::new()))
                        .unwrap_or(Type::Unknown);
                    let limit = if matches!(typ, Type::Dynamic(_)) {
                        3
                    } else {
                        2
                    };
                    if !matches!(typ, Type::Slice(_) | Type::Dynamic(_)) || args.len() > limit {
                        return Ok(false);
                    }
                }
                let approved = library.is_some() || primitive(&mut self.resolver, callee);
                if self.resolver.denotes_type(callee) {
                    let typ = self
                        .resolver
                        .specialized_type(callee, &Substitutions::new());
                    if matches!(typ, Type::Pointer(_) | Type::Procedure(_) | Type::Function(_, _))
                        || matches!(typ,Type::Scalar {ref name,..}|Type::String {ref name,..} if ["rawptr","cstring","any","typeid"].contains(&name.as_str()))
                    {
                        return Ok(false);
                    }
                }
                if builtin.as_deref() == Some("#config") && !args.is_empty() {
                    args.remove(0);
                }
                let targets = self.resolver.call_plans(node, &Substitutions::new());
                let direct = self.resolver.symbol(callee).is_none_or(|index| {
                    let symbol = &self.resolver.symbols[index];
                    symbol.constant && !symbol.immutable && !symbol.parameter && !symbol.result
                });
                let eligible = direct
                    && !targets.is_empty()
                    && targets.iter().all(|plan| {
                        self.kind(plan.procedure) == "Procedure"
                            && self.role(plan.procedure, "body").is_some()
                    });
                if builtin.is_none()
                    && !approved
                    && !self.resolver.denotes_type(callee)
                    && !eligible
                {
                    return Ok(false);
                }
                if !targets.is_empty()
                    && self.explicit_arguments == 0
                    && targets.iter().any(|plan| {
                        self.source(plan.procedure).node(plan.procedure.node).data["pure"] != true
                    })
                {
                    if !self.project.options.comptime.aggressive() || !self.automatic(node) {return Ok(false);}
                }
                for arg in args {
                    if !self.known_in(type_only, arg, &mut seen.clone())? {
                        return Ok(false);
                    }
                }
                if !type_only && self.automatic(node) {
                    self.evaluate(node)?;
                    if self.project.options.comptime.aggressive() && self.ordinary_key(node).is_some() {return Ok(self.value(node).is_some());}
                } else if self.explicit_arguments == 0 && self.has_runtime
                    && !self.project.options.comptime.overrides_runtime()
                    && targets.iter().any(|plan| self.runtime_barrier(plan.procedure, &plan.bindings))
                {
                    // Known operands do not make the result of a blocked call
                    // a constant argument of its parent. Explicit requests
                    // still get the helper's diagnostic at the barrier.
                    return Ok(false);
                }
                return Ok(true);
            }
            "FieldValue" => {
                return self
                    .role(node, "value")
                    .map(|value| self.known_in(type_only, value, seen))
                    .unwrap_or(Ok(false))
            }
            "Compound" | "Interpolation" | "SwitchResults" => {
                if ast.kind == "Compound"
                    && self.role(node, "type").is_some_and(|typ| {
                        source_location_dependent(&self.resolver, typ, &mut HashSet::new())
                    })
                {
                    return Ok(false);
                }
                let group = if ast.kind == "Compound" {
                    "elems"
                } else {
                    "args"
                };
                for value in self.group(node, group) {
                    if !self.known_in(type_only, value, &mut seen.clone())? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            "Paren" | "Unary" | "CaseComparison" | "Cast" => {
                if ast.kind == "Unary" && ast.op == "&" {
                    return Ok(false);
                }
                if ast.kind == "Cast" && ast.op == "transmute" {
                    let typ = self
                        .role(node, "type")
                        .map(|typ| self.resolver.specialized_type(typ, &Substitutions::new()))
                        .unwrap_or(Type::Unknown);
                    let input = self
                        .role(node, "expr")
                        .map(|value| self.resolver.specialized_type(value, &Substitutions::new()))
                        .unwrap_or(Type::Unknown);
                    if crate::purity::Purity::scalar_transmute(&typ) != Some(true)
                        || crate::purity::Purity::scalar_transmute(&input) != Some(true)
                    {
                        return Ok(false);
                    }
                }
                return self
                    .role(node, "expr")
                    .map(|value| self.known_in(type_only, value, seen))
                    .unwrap_or(Ok(false));
            }
            "Slice" | "Index" => {
                for role in if ast.kind == "Slice" {
                    &["expr", "low", "high"][..]
                } else {
                    &["expr", "index"][..]
                } {
                    if let Some(value) = self.role(node, role) {
                        if !self.known_in(type_only, value, &mut seen.clone())? {
                            return Ok(false);
                        }
                    }
                }
                return Ok(true);
            }
            "Binary" => {
                let (Some(left), Some(right)) = (self.role(node, "left"), self.role(node, "right"))
                else {
                    return Ok(false);
                };
                if !self.known_in(type_only, left, &mut seen.clone())? {
                    return Ok(false);
                }
                if ["&&", "||"].contains(&ast.op.as_str()) {
                    let selected = if type_only {
                        self.resolver.condition(left)
                    } else { Some(self.boolean(left)?) };
                    if ast.op == "&&" && selected == Some(false) || ast.op == "||" && selected == Some(true) {
                        return Ok(true);
                    }
                }
                let ready = self.known_in(type_only, right, &mut seen.clone())?;
                if ready && !type_only && self.numeric_power(node) {
                    self.evaluate(node)?;
                }
                return Ok(ready);
            }
            "Ternary" | "WhenExpr" => {
                let Some(condition) = self.role(node, "cond") else {
                    return Ok(false);
                };
                if !self.known_in(type_only, condition, &mut seen.clone())? {
                    return Ok(false);
                }
                let selected = if type_only {
                    self.resolver.condition(condition)
                } else { Some(self.boolean(condition)?) };
                let Some(selected) = selected else {
                    for branch in ["x", "y"] {
                        let Some(value) = self.role(node, branch) else { return Ok(false); };
                        if !self.known_in(true, value, &mut seen.clone())? { return Ok(false); }
                    }
                    return Ok(true);
                };
                return self
                    .role(node, if selected { "x" } else { "y" })
                    .map(|value| self.known_in(type_only, value, seen))
                    .unwrap_or(Ok(false));
            }
            "SwitchExpr" | "CompileSwitchExpr" => {
                if let Some(selector) = self.role(node, "selector") {
                    if !self.known_in(type_only, selector, &mut seen.clone())? {
                        return Ok(false);
                    }
                }
                for (index, case) in ordered_cases(&ast.data["cases"]) {
                    if type_only {
                        for span in case["matches"].as_array().into_iter().flatten()
                            .chain(std::iter::once(&case["result"])) {
                            let Some(id) = Span::from_wire(span).and_then(|s| source.at(s, node.node))
                                else { return Ok(false); };
                            if !self.known_in(true, Ref {node:id, ..node}, &mut seen.clone())? { return Ok(false); }
                        }
                        continue;
                    }
                    let CaseDecision::Selected(selected) =
                        self.case_decision(node, index, case, seen, None, CaseDemand::Strict)?
                    else {
                        return Ok(false);
                    };
                    if selected {
                        return Span::from_wire(&case["result"])
                            .and_then(|span| source.at(span, node.node))
                            .map(|value| {
                                self.known_in(type_only,
                                    Ref {
                                        file: node.file,
                                        node: value,
                                    },
                                    seen,
                                )
                            })
                            .unwrap_or(Ok(false));
                    }
                }
                if type_only { return Ok(true); }
            }
            _ => {}
        }
        Ok(false)
    }
    // Test a prefix only. Building a helper for the whole comma list would
    // extract nested #run dependencies even in an unreachable alternative.
    fn case_decision(
        &mut self, node: Ref, index: usize, case: &Value, seen: &BTreeSet<Ref>,
        request: Option<Span>, demand: CaseDemand,
    ) -> Result<CaseDecision> {
        let source = self.source(node);
        let matches = case["matches"].as_array().map(Vec::as_slice).unwrap_or_default();
        if matches.is_empty() {
            return Ok(CaseDecision::Selected(true));
        }
        let operand = request.and_then(|span| matches.iter().position(|raw| {
            Span::from_wire(raw).is_some_and(|m| m.contains(span))
        }));
        // Keep ordinary literal lists on the single-helper path.
        let mut lazy = operand.is_some() || matches.iter().skip(1).any(|raw| {
            Span::from_wire(raw).and_then(|s| source.at(s, node.node))
                .is_none_or(|id| !matches!(source.node(id).kind.as_str(), "Literal" | "ImplicitSelector"))
        });
        // An undecided earlier match makes this path conditional, not dead.
        // Keep checking independent labels for explicit requests. A later
        // certain match still rules out every following alternative.
        let hit = if operand.is_some() { CaseDecision::Operand(false) } else { CaseDecision::Selected(true) };
        let mut uncertain = false;
        for (i, raw) in matches.iter().enumerate() {
            if operand == Some(i) {
                return Ok(CaseDecision::Operand(true));
            }
            if let Some(id) = Span::from_wire(raw).and_then(|s| source.at(s, node.node)) {
                let label = Ref { node: id, ..node };
                // Don't launch optional calls to decide a label which might
                // be skipped at runtime. Explicit operands remain mandatory.
                let conditional = uncertain || demand == CaseDemand::Conditional;
                let speculative = conditional && self.value(label).is_none()
                    && !matches!(self.kind(label), "Run" | "Literal" | "ImplicitSelector")
                    && self.resolver.constant_value(label, &Substitutions::new(), None).is_none();
                if matches!(demand, CaseDemand::RuntimeBool(_)) || speculative
                    || !self.known_seen(label, &mut seen.clone())?
                {
                    if demand == CaseDemand::Strict {
                        return Ok(CaseDecision::Unknown);
                    }
                    lazy = true;
                    let selector = match (demand, self.role(node, "selector")) {
                        (CaseDemand::RuntimeBool(v), _) => Some(v),
                        (_, Some(s)) => self.fixed_truth(s),
                        (_, None) => Some(true),
                    };
                    match selector.zip(self.fixed_truth(label)) {
                        Some((x, y)) if x == y => return Ok(hit),
                        Some(_) => {}
                        None => uncertain = true,
                    }
                    continue;
                }
            } else if matches!(demand, CaseDemand::RuntimeBool(_)) {
                return Ok(CaseDecision::Unknown);
            }
            if lazy && self.execute(node, Mode::Case(index, Some(i)))?["value"] == true {
                return Ok(hit);
            }
        }
        if uncertain {
            return Ok(CaseDecision::Unknown);
        }
        Ok(CaseDecision::Selected(!lazy && self.execute(node, Mode::Case(index, None))?["value"] == true))
    }
    pub(super) fn required_evaluations(&mut self, graph: &Closure) -> BTreeSet<Ref> {
        let mut required = graph.nested_runs.clone();
        for declaration in &graph.keep {
            for request in self.resolver.declaration_evaluations(*declaration) {
                if self.automatic(request) { required.insert(request); }
            }
        }
        required
    }
    fn execute(&mut self, node: Ref, mode: Mode) -> Result<Value> {
        let roots = request_roots(self.source(node), node, mode);
        let graph = Extraction::build(&mut self.resolver, &roots).map_err(|mut error| {
            error.evaluation_ineligible = !error.diagnostics.is_empty(); error
        })?;
        for nested in self.required_evaluations(&graph) {
            if self.value(nested).is_none() && !self.cases.contains_key(&nested) {
                self.evaluate(nested)?;
            }
        }
        let prepared = self.prepared_key(node, &roots, &graph, mode);
        let mut cache_misses = self
            .failed_scalar_targets
            .get(&node)
            .cloned()
            .into_iter()
            .collect::<BTreeSet<_>>();
        if let Some(key) = &prepared {
            let (value, target) = self.cache.borrow_mut().prepared(
                Some(key),
                self.failed_scalar_targets.get(&node).map(String::as_str),
            );
            if let Some(value) = value {
                self.execution_records.insert(
                    node,
                    scalar::ExecutionRecord {
                        target,
                        keep: graph.keep,
                        procedures: graph.procedures,
                    },
                );
                return Ok(value);
            }
            cache_misses.extend(target);
        }
        if matches!(mode, Mode::Value) {
            if let Some(value) = self.batch(node)? { return Ok(value); }
        }
        let skips = self
            .inactive
            .iter()
            .map(|node| (*node, self.unchecked.contains(node)))
            .collect();
        let executed = self.project.execute_evaluation_with_context(
            node,
            self.timeout,
            &Context {
                batch: &[],
                results: &self.results,
                skips: &skips,
                cases: &self.cases,
                bindings: &self.specializations.bindings,
                frames: &self.specializations.frames,
                cache: Some(&self.cache),
                cache_misses: &cache_misses,
            },
            mode,
        )?;
        if matches!(mode, Mode::Value) {
            self.cache
                .borrow()
                .remember(prepared.as_deref(), executed.target.as_deref());
            self.execution_records.insert(
                node,
                scalar::ExecutionRecord {
                    target: executed.target,
                    keep: graph.keep,
                    procedures: graph.procedures,
                },
            );
        }
        let mut value = executed.value;
        if value["kind"] == "specialized" {
            let names = value["types"]
                .as_array()
                .ok_or_else(|| self.fail(node, "Invalid specialization metadata."))?;
            let mut names = names.iter();
            for binding in self
                .specializations
                .bindings
                .values_mut()
                .filter(|binding| binding.value.is_none())
            {
                let packet = names
                    .next()
                    .ok_or_else(|| Error::new("Invalid specialization metadata."))?;
                let bytes =
                    crate::values::bytes(packet).map_err(|error| Error::new(error.to_string()))?;
                let mut canonical = String::from_utf8(bytes)
                    .map_err(|_| Error::new("Invalid specialization type name."))?;
                for source in self
                    .project
                    .sources
                    .iter()
                    .filter(|source| source.shared_native)
                {
                    if let Some(span) = source.node(NodeId(0)).spans.get("package") {
                        let internal = format!(
                            "thor_eval_{}",
                            &crate::digest::sha256(
                                source.path.parent().unwrap().to_string_lossy().as_bytes()
                            )[..12]
                        );
                        canonical = canonical.replace(
                            &(internal + "."),
                            &(source.raw[span.start..span.end].to_string() + "."),
                        );
                    }
                }
                binding.canonical = canonical;
            }
            if names.next().is_some() {
                return Err(self.fail(node, "Invalid specialization metadata."));
            }
            return Ok(value["value"].take());
        }
        Ok(value)
    }
    fn ensure_runs(&mut self, node: Ref) -> Result<()> {
        for child in self.children(node) {
            if self.kind(child) == "Run" && self.value(child).is_none() && !self.is_skipped(child)
                || self.automatic(child) && !self.busy.contains(&self.key(child))
            {
                self.evaluate(child)?;
            }
        }
        Ok(())
    }
    pub fn boolean(&mut self, node: Ref) -> Result<bool> {
        if let Some(crate::semantics::Constant::Boolean(value)) =
            self.resolver
                .constant_value(node, &Substitutions::new(), None)
        {
            return Ok(value);
        }
        let key = self.key(node);
        if !self.guard_busy.insert(key.clone()) {
            return Err(self.fail(node, "Cyclic compile-time selection dependency."));
        }
        let result = (|| {
            self.ensure_runs(node)?;
            let data = self.execute(node, Mode::Condition)?;
            data["value"].as_bool().ok_or_else(|| {
                self.fail(node, "Compile-time selection requires a boolean condition.")
            })
        })();
        self.guard_busy.remove(&key);
        result
    }
    // An unknown operand can still leave only one possible branch. This
    // query only gates explicit requests. Never replace the guard itself:
    // the runtime operand can have observable effects.
    fn fixed_truth(&self, node: Ref) -> Option<bool> {
        let ast = self.source(node).node(node.node);
        match ast.kind.as_str() {
            "Paren" => self.fixed_truth(self.role(node, "expr")?),
            "Unary" if ast.op == "!" => Some(!self.fixed_truth(self.role(node, "expr")?)?),
            "Binary" if ast.op == "&&" || ast.op == "||" => {
                let stop = ast.op == "||";
                match self.fixed_truth(self.role(node, "left")?) {
                    Some(v) if v == stop => Some(stop),
                    Some(_) => self.fixed_truth(self.role(node, "right")?),
                    None => self.fixed_truth(self.role(node, "right")?).filter(|v| *v == stop),
                }
            }
            _ => match self.source(node).text(node.node) {
                "true" => Some(true),
                "false" => Some(false),
                _ => None,
            },
        }
    }
    fn branch_truth(&mut self, condition: Ref, required: bool) -> Result<Option<bool>> {
        if self.known(condition)? {
            self.boolean(condition).map(Some)
        } else if required {
            Ok(self.fixed_truth(condition))
        } else {
            Ok(None)
        }
    }
    pub fn active(&mut self, node: Ref, specialization: bool) -> Result<Option<bool>> {
        let source = self.source(node);
        let span = source.node(node.node).span;
        for id in source
            .ancestors(node.node)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
        {
            let parent = Ref {
                file: node.file,
                node: id,
            };
            let ast = source.node(id);
            // Observe enclosing decisions, but never run guards inside a query.
            if ast.kind == "Call" && self.kind(node) == "Run"
                && crate::resulttypes::type_query(&self.resolver, parent) {
                break;
            }
            if specialization
                && ["If", "Ternary", "Binary", "For", "Range", "SwitchExpr"]
                    .contains(&ast.kind.as_str())
            {
                continue;
            }
            let inside = |value: Option<Ref>| {
                value.is_some_and(|value| source.node(value.node).span.contains(span))
            };
            if ["When", "WhenExpr", "Ternary", "If"].contains(&ast.kind.as_str()) {
                let Some(condition) = self.role(parent, "cond") else {
                    continue;
                };
                if inside(Some(condition)) {
                    continue;
                }
                let required = self.kind(node) == "Run" && matches!(ast.kind.as_str(), "If" | "Ternary");
                let Some(selected) = self.branch_truth(condition, required)? else {
                    if required { continue; }
                    return Ok(None);
                };
                let yes = self.role(
                    parent,
                    if ["When", "If"].contains(&ast.kind.as_str()) {
                        "body"
                    } else {
                        "x"
                    },
                );
                let no = self.role(
                    parent,
                    if ["When", "If"].contains(&ast.kind.as_str()) {
                        "else"
                    } else {
                        "y"
                    },
                );
                if inside(yes) && !selected || inside(no) && selected {
                    if ["When", "WhenExpr"].contains(&ast.kind.as_str()) {
                        self.mark_unchecked(node);
                    }
                    return Ok(Some(false));
                }
            } else if ast.kind == "Binary" && ["&&", "||"].contains(&ast.op.as_str()) {
                if inside(self.role(parent, "right")) {
                    let Some(left) = self.role(parent, "left") else {
                        continue;
                    };
                    let required = self.kind(node) == "Run";
                    let Some(selected) = self.branch_truth(left, required)? else {
                        if required { continue; }
                        return Ok(None);
                    };
                    if ast.op == "&&" && !selected || ast.op == "||" && selected {
                        return Ok(Some(false));
                    }
                }
            } else if ["For", "Range"].contains(&ast.kind.as_str()) {
                if inside(self.role(parent, "body"))
                    || ast.kind == "For" && inside(self.role(parent, "post"))
                {
                    if let Some(condition) = self.role(parent, "cond") {
                        if let Some(selected) = self.branch_truth(condition, self.kind(node) == "Run")? {
                            if !selected {
                                return Ok(Some(false));
                            }
                            continue;
                        }
                    }
                    if self.kind(node) != "Run" {
                        return Ok(None);
                    }
                }
            } else if ["CompileSwitch", "CompileSwitchExpr", "SwitchExpr"]
                .contains(&ast.kind.as_str())
            {
                let selector = self.role(parent, "selector");
                if inside(selector) {
                    continue;
                }
                // As for a runtime if, an undecided arm still needs explicit
                // requests. Keep walking ancestors to honor nested dead arms.
                let required = ast.kind == "SwitchExpr" && self.kind(node) == "Run";
                let mut demand = if required { CaseDemand::Required } else { CaseDemand::Strict };
                if let Some(selector) = selector {
                    if !self.known(selector)? {
                        if !required { return Ok(None); }
                        let Some(value) = self.fixed_truth(selector) else { continue; };
                        demand = CaseDemand::RuntimeBool(value);
                    }
                }
                for (index, case) in ordered_cases(&ast.data["cases"]) {
                    let inside = case["start"]
                        .as_u64()
                        .is_some_and(|start| start as usize <= span.start)
                        && case["end"]
                            .as_u64()
                            .is_some_and(|end| span.end <= end as usize);
                    let selected = match self.case_decision(
                        parent, index, case, &BTreeSet::new(), Some(span), demand,
                    )? {
                        CaseDecision::Unknown if required => {
                            if inside { break; }
                            if demand == CaseDemand::Required {
                                demand = CaseDemand::Conditional;
                            }
                            continue;
                        }
                        CaseDecision::Unknown => return Ok(None),
                        CaseDecision::Operand(true) => break,
                        CaseDecision::Operand(false) => false,
                        CaseDecision::Selected(value) => value,
                    };
                    if inside && selected {
                        // This ancestor admits the request. An inner switch,
                        // when, short-circuit operand or loop may still skip it.
                        break;
                    }
                    if inside || selected {
                        if ast.kind != "SwitchExpr" {
                            self.mark_unchecked(node);
                        }
                        return Ok(Some(false));
                    }
                }
            }
        }
        Ok(Some(true))
    }
    pub fn evaluate(&mut self, node: Ref) -> Result<Option<Value>> {
        if self.unbound_generic(node) {
            return Ok(None);
        }
        if let Some(value) = self.value(node) {
            return Ok(Some(value.clone()));
        }
        let key = self.key(node);
        if !self.busy.insert(key.clone()) {
            return Err(self.fail(node, "Cyclic #run or automatic fn constant dependency."));
        }
        let result = self.evaluate_inner(node);
        self.busy.remove(&key);
        result
    }
    fn arguments_ready(&mut self, node: Ref, call: Ref, type_only: bool) -> Result<bool> {
        if self.kind(node) == "Run" || self.kind(node) == "Comprehension" {
            self.explicit_arguments += 1;
        }
        let args = if self.kind(call) == "Call" {
            self.group(call, "args")
        } else if self.kind(call) == "Binary" {
            vec![
                self.role(call, "left").unwrap(),
                self.role(call, "right").unwrap(),
            ]
        } else {
            self.role(call, "expr").into_iter().collect()
        };
        let ready = (|| {
            for arg in args {
                if !self.known_in(type_only, arg, &mut BTreeSet::new())? {
                    if self.kind(node) == "Run" {
                        return Err(self.fail(arg,"#run arguments and required types must be compile-time known; runtime storage is not a constant."));
                    }
                    if self.kind(node) == "Comprehension" {
                        return Err(self.fail(arg,"Compile-time comprehension inputs and bounds must be compile-time known; runtime storage is not a constant."));
                    }
                    if crate::extremaplan::plan(&self.resolver, call).is_some() && self.constant_context(node) {
                        return Err(self.fail(arg,"Constant min/max expansion inputs must be compile-time known; runtime storage is not a constant."));
                    }
                    return Ok(false);
                }
            }
            Ok(true)
        })();
        if self.kind(node) == "Run" || self.kind(node) == "Comprehension" {
            self.explicit_arguments -= 1;
        }
        ready
    }
    fn evaluate_inner(&mut self, node: Ref) -> Result<Option<Value>> {
        // A marked call in a query has phase and type obligations, but no
        // demand. Never execute its guards, consult scalar hits, or run a helper.
        let type_only = self.kind(node) == "Run" && crate::resulttypes::type_operand(&self.resolver, node);
        match self.active(node, false)? {
            None => {
                self.skip(node, false);
                return Ok(None);
            }
            Some(false) => {
                self.skip(node, true);
                return Ok(None);
            }
            Some(true) => {}
        }
        let call = self.call(node);
        if self.kind(node) == "Comprehension" && self.role(node, "type").is_some() {
            return Err(self.fail(node,"Use bare [expression for ...] for a compile-time fixed array; typed allocated comprehensions require a runtime binding."));
        }
        if self.kind(call) != "Call" && !["Binary", "Comprehension"].contains(&self.kind(call)) {
            return Err(self.fail(node, "#run requires a direct eligible procedure call."));
        }
        if self.kind(call) == "Call" {
            let callee = self.role(call, "callee").unwrap_or(call);
            let io = FlowEvaluator {
                resolver: &mut self.resolver,
                arena: &mut Arena::default(),
            }
            .io_call(call);
            if io {
                return Err(self.fail(node, self.io_message(call)));
            }
            if !type_only && self.kind(node) == "Run" {
                if let Some(value) = self.load_scalar(node) {
                    // A scalar hit supplies only the outer value. Its type
                    // witness still contains the argument expressions. Visit
                    // them under the same explicit demand as a cold request.
                    if !self.arguments_ready(node, call, false)? {
                        return Ok(None);
                    }
                    self.results.insert(node, value.clone());
                    self.resolver.remember_evaluation(node, value.clone());
                    return Ok(Some(value));
                }
            }
            let plans = self.resolver.call_plans(call, &Substitutions::new());
            let builtin = self.builtin(call);
            let approved = approved_library(&self.resolver, callee).is_some()
                || primitive(&mut self.resolver, callee);
            let direct = self.resolver.symbol(callee).is_none_or(|index| {
                let symbol = &self.resolver.symbols[index];
                symbol.constant && !symbol.immutable && !symbol.parameter && !symbol.result
                    || self.resolver.bound_constants.get(&(symbol.reference,symbol.name.clone()))
                        .is_some_and(|(_,value)|crate::specialization::callback_value(value).is_some())
            });
            let fallback = (direct && plans.is_empty()).then(|| self.resolver.candidates(callee));
            let inspectable = |target| {
                self.kind(target) == "Procedure" && self.role(target, "body").is_some()
            };
            let targets = direct && if let Some(candidates) = fallback {
                // Let the helper's checker diagnose argument errors for a
                // direct overload group whose implementations are available.
                // Purity verification still runs before the helper can execute.
                !candidates.is_empty() && candidates.into_iter().all(inspectable)
            } else {
                plans.iter().any(|plan| inspectable(plan.procedure))
            };
            let constructor=self.role(call,"callee").is_some_and(|callee|self.resolver.denotes_type(callee)&&self.resolver.type_of(callee).big_name().is_some());
            if !targets && builtin.is_none() && !approved && !constructor {
                // A file-local declaration from another source cannot supply
                // a target. Explain that miss before the generic call error.
                if let Some(message) = self.resolver.private_call_reason(callee) {
                    return Err(self.fail(callee, message));
                }
                if library_origin(&self.resolver, callee)
                    .is_some_and(|(path, _)| path == "base:intrinsics")
                {
                    return Err(self.fail(node,format!("#run cannot evaluate compiler intrinsic '{}': it is not an eligible pure operation.",self.source(callee).text(callee.node))));
                }
                if library_origin(&self.resolver, callee).is_some() {
                    return Err(self.fail(node,format!("#run cannot verify '{}': no eligible procedure body is available; foreign and unresolved implementations are not eligible.",self.source(callee).text(callee.node))));
                }
                return Err(self.fail(node,"#run requires a resolved direct call; indirect and foreign calls are not eligible."));
            }
            if self.explicit_allocator(call) {
                return Err(self.fail(call,"Compile-time calls cannot select an allocator; use the evaluation scratch allocator."));
            }
            if self.kind(node) == "Run" {
                if let [plan] = plans.as_slice() {
                    let sig = self.source(plan.signature).node(plan.signature.node);
                    let count = self.resolver.fields(plan.signature, "results").len();
                    if count != 1
                        && sig.data["optional_ok"] != true
                        && sig.data["optional_allocator_error"] != true
                    {
                        return Err(self.fail(node,format!("#run requires exactly one supported result value; this procedure returns {count} values.")));
                    }
                }
            }
        }
        if !self.arguments_ready(node, call, type_only)? || type_only {
            return Ok(None);
        }
        if self.kind(call) == "Call" {
            self.process_specialization(call)?;
        }
        self.ensure_runs(call)?;
        let value = if let Some(value) = self.integer_power(call)? {
            value
        } else {
            match self.execute(call, Mode::Value) {
                Ok(value)=>value,
                // Only an optional ordinary call can fall back before helper execution.
                // A #run in a runtime binding is mandatory even outside a constant context.
                Err(error) if error.evaluation_ineligible && self.kind(node) == "Call"
                    && self.project.options.comptime.aggressive()
                    && !self.constant_context(node) && self.ordinary_key(call).is_some()=>{
                    if let Some(key)=self.ordinary_key(call) {self.policy_calls.insert(key,false);}
                    self.skip(node,false);return Ok(None);
                }
                Err(error)=>return Err(error),
            }
        };
        let bindings = self.specializations.relevant(node, &self.resolver);
        if bindings.is_empty() {
            self.results.insert(node, value.clone());
        } else {
            self.cases.entry(node).or_default().insert(
                Specializations::fingerprint(&bindings, &self.resolver),
                EvaluatedCase {
                    bindings,
                    value: value.clone(),
                    skipped: None,
                },
            );
        }
        self.resolver.remember_evaluation(node, value.clone());
        if self.kind(node) == "Run" {
            self.save_scalar(node);
        }
        Ok(Some(value))
    }
    pub fn evaluate_all(&mut self) -> Result<()> {
        for (file, source) in self.project.sources.iter().enumerate() {
            if source.shared_native
                || source.excluded
                || self
                    .work_sources
                    .as_ref()
                    .is_some_and(|sources| !sources.contains(&file))
            {
                continue;
            }
            for index in 0..source.nodes.len() {
                let node = Ref {
                    file,
                    node: NodeId(index),
                };
                if (self.kind(node) == "Run" || self.automatic(node))
                    && self.value(node).is_none()
                    && !self.is_skipped(node)
                {
                    self.evaluate(node)?;
                }
                if self.kind(node) == "Call" {
                    self.process_specialization(node)?;
                    if self.project.options.comptime.aggressive() {self.required_ordinary_rejection(node)?;}
                }
            }
        }
        let skips = self
            .inactive
            .iter()
            .map(|node| (*node, self.unchecked.contains(node)))
            .collect();
        self.project
            .resolve_evaluation_identities(&self.results, &skips, &mut self.cases)
    }
}
