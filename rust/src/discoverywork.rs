//! Discovery worklists survive append-only loading of new SDK namespaces.
//! Closed positive types and call plans survive independent namespace appends.
//! Record shapes and effects are checked again against the enlarged graph.
use crate::{ast::{NodeId, Source}, semantics::{Ref, Resolver, Type}};
use std::collections::{HashMap, HashSet};
use std::path::Path;

#[derive(Default)]
pub(super) struct Work {
    sources: Vec<Source>,
    queries: Vec<Ref>,
    complete: HashMap<Ref, Type>,
    calls: crate::semantics::ClosedCalls,
    flags: Vec<String>,
    logical_mode: bool,
    pub roots: Vec<Ref>,
    pub requests: Vec<Ref>,
}
impl Work {
    fn extends(&self, sources: &[Source]) -> bool {
        let count = self.sources.len();
        if sources.len() < count || !self.sources.iter().zip(sources).all(|(old, current)|
            crate::semantics::resolver_policy::same_source(old, current)) { return false; }
        let packages = self.sources.iter().filter_map(|source|source.path.parent()).collect::<HashSet<_>>();
        // New files in an existing namespace can extend overloads/definitions.
        // A new Thor file can also change logical-type activation globally.
        sources[count..].iter().all(|source| !source.thor
            && source.path.parent().is_none_or(|path|!packages.contains(path)))
    }
    pub fn update(&mut self, resolver: &mut Resolver<'_>, runtime: &Path) {
        let logical_mode = resolver.sources.iter().position(|source|source.thor)
            .is_some_and(|file|resolver.logical_enabled(file));
        if !self.extends(resolver.sources) || self.flags != resolver.flags || self.logical_mode != logical_mode {
            *self = Self::default();
            crate::profile::count("discovery.worklist_resets", 1);
        }
        if Self::ordinary(resolver) {
            crate::profile::count("discovery.call_plan_reuses", self.calls.values().map(|contexts|contexts.len() as u64).sum());
            resolver.adopt_closed_calls(std::mem::take(&mut self.calls));
        } else {
            self.calls.clear();
        }
        for (file, source) in resolver.sources.iter().enumerate().skip(self.sources.len()) {
            crate::profile::count("discovery.source_scans", 1);
            for (index, node) in source.nodes.iter().enumerate() {
                let reference = Ref {file, node:NodeId(index)};
                if !source.shared_native && !source.path.starts_with(runtime) && node.immutable {
                    self.queries.extend(source.group(reference.node, "names").iter()
                        .map(|node| Ref {file, node:*node}));
                }
                if node.data["pure"] == true { self.roots.push(reference); }
                if node.kind == "Run" {
                    self.requests.extend(source.descendants(reference.node)
                        .filter(|id|source.node(*id).kind == "Call")
                        .map(|node|Ref {file,node}));
                }
            }
        }
        self.sources = resolver.sources.to_vec();
        self.flags = resolver.flags.clone();
        self.logical_mode = logical_mode;
    }
    pub fn retain_calls(&mut self, resolver: &mut Resolver<'_>) {
        // take_closed_calls only moves plans checked at publication time.
        if Self::ordinary(resolver) {
            self.calls = resolver.take_closed_calls();
        } else {
            self.calls.clear();
        }
    }
    fn ordinary(resolver: &Resolver<'_>) -> bool {
        resolver.bound_types.is_empty() && resolver.bound_constants.is_empty()
            && resolver.evaluated.is_empty() && resolver.logical_constants.is_empty()
            && resolver.context_hints.is_empty() && resolver.parameter_witnesses.is_empty()
    }
    pub fn types(&mut self, resolver: &mut Resolver<'_>) -> Vec<Type> {
        let ordinary = Self::ordinary(resolver);
        if !ordinary { self.complete.clear(); }
        self.queries.iter().map(|query| {
            if let Some(typ) = self.complete.get(query) {
                crate::profile::count("discovery.type_query_reuses", 1);
                resolver.adopt_closed_type(*query, typ.clone());
                return typ.clone();
            }
            crate::profile::count("discovery.type_queries", 1);
            let epoch = resolver.resolution_epoch();
            let typ = resolver.type_of(*query);
            // This deliberately uses the whole pending set. Even an answer
            // obtained through a memoized partial dependency is excluded. A
            // later retry may promote more queries after imports are complete.
            if ordinary && typ.resolved() && epoch == resolver.resolution_epoch() && resolver.cache_exportable() {
                self.complete.insert(*query, typ.clone());
            }
            typ
        }).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn source(path: &str, thor: bool) -> Source {
        Source::from_frontend(path.into(), "x".into(), serde_json::json!({
            "nodes":[{"kind":"File","start":0,"end":1,"parent":-1}],
            "features":[],"edits":[],"selections":[]
        }), thor).unwrap()
    }
    #[test]
    fn append_guard_rejects_changed_syntax_views_roots_and_existing_namespaces() {
        let old = vec![source("/project/main.thor",true)];
        let work = Work {sources:old.clone(), ..Work::default()};
        let mut added = old.clone(); added.push(source("/sdk/library.odin",false));
        if !work.extends(&old) || !work.extends(&added) { panic!("closed namespace rejected"); }
        for next in [vec![source("/project/main.thor",true)],
            vec![old[0].clone(),source("/project/more.odin",false)],
            vec![old[0].clone(),source("/other/main.thor",true)]] {
            if work.extends(&next) { panic!("changing lookup universe reused queries"); }
        }
        let mut changed = old.clone(); changed[0].shared_native = true;
        if work.extends(&changed) { panic!("source view change ignored"); }
        changed = old.clone(); changed[0].collection_roots.insert("core".into(),"/new".into());
        if work.extends(&changed) { panic!("collection change ignored"); }
        changed = old.clone(); changed[0].support_collection = "private_runtime".into();
        if work.extends(&changed) { panic!("renamed support collection ignored"); }
    }

    #[test]
    fn closed_calls_move_only_between_compatible_unbound_graphs() {
        use crate::semantics::{CallPlan, Substitutions};
        let sources = vec![source("/project/main.thor",true)];
        let site = Ref {file:0,node:NodeId(0)};
        for change in 0..9 {
            let mut work = Work {sources:sources.clone(), ..Work::default()};
            work.calls.entry(site).or_default().insert(Substitutions::new(),vec![CallPlan {
                procedure:site, signature:site, arguments:vec![], bindings:Substitutions::new(),
            }]);
            if change == 8 { work.logical_mode = true; }
            let mut next = sources.clone();
            match change {
                1 => next.push(source("/project/extra.odin",false)),
                2 => next.push(source("/other/extra.thor",true)),
                3 => next[0] = source("/project/main.thor",true),
                4 => next[0].shared_native = true,
                _ => next.push(source("/sdk/extra.odin",false)),
            }
            let flags = if change == 5 { vec!["-debug".into()] } else { vec![] };
            let mut resolver = Resolver::with_flags(&next,&flags);
            if change == 6 { resolver.bound_types.insert((site,"T".into()),Type::scalar("int")); }
            if change == 7 { resolver.evaluated.insert(site,serde_json::json!(7)); }
            work.update(&mut resolver,Path::new("/runtime"));
            let adopted = resolver.take_closed_calls();
            if adopted.contains_key(&site) != (change == 0) {
                panic!("closed calls crossed incompatible graph change {change}");
            }
            if change == 0 {
                resolver.adopt_closed_calls(adopted);
                work.retain_calls(&mut resolver);
                if !work.calls.contains_key(&site) || !resolver.take_closed_calls().is_empty() {
                    panic!("closed calls were not transferred for the next pass");
                }
            }
        }
    }
}
