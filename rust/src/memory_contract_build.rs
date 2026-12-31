//! Mandatory checks are driven by explicit specifications, independently of
//! lint selection. A reverse use index carries obligations through wrappers.
//! Unrelated procedures never need a body proof.
use super::*;
use crate::source_uses;
use std::collections::VecDeque;

fn attribute_key(s: &Source, i: NodeId) -> &str {
    s.text(s.role(i, "field").unwrap_or(i))
}

fn candidates(s: &Source) -> bool {
    s.thor && !s.excluded && s.raw.contains("contract") && s.raw.contains('@')
}

pub(crate) fn present(sources: &[Source]) -> bool {
    sources.iter().any(concurrent::imports)
        || sources.iter().filter(|s| candidates(s)).any(|s| {
            s.nodes.iter().enumerate().any(|(i, n)| {
                n.kind == "Attribute"
                    && s.group(NodeId(i), "elems")
                        .iter()
                        .any(|item| matches!(attribute_key(s, *item), "contract" | "vet_contract"))
            })
        })
}

pub(crate) fn validate(
    r: &mut Resolver<'_>,
    collect: bool,
    checked_fns: Option<&crate::fnsafety::Proofs>,
    plan: Option<&crate::evaluation::Plan>,
) -> Result<Option<Box<ContractSites>>> {
    let _phase = crate::profile::span("analysis.contracts");
    let mut specs = vec![];
    for (file, s) in r.sources.iter().enumerate().filter(|(_, s)| candidates(s)) {
        for (i, n) in s.nodes.iter().enumerate() {
            if n.kind != "Attribute"
                || plan.is_some_and(|p| !p.emits(s, n.parent.unwrap_or(NodeId(i))))
                || !r.active_definition(Ref {
                    file,
                    node: NodeId(i),
                })
            {
                continue;
            }
            for &item in s.group(NodeId(i), "elems") {
                match attribute_key(s,item) {
                    "vet_contract"=>return Err(Error::at(s,s.node(item).span,
                        "The vet_contract attribute was replaced by @(contract={...}). Use dotted clauses, e.g. @(contract={.read(xs), .return_view(xs)}).")),
                    "contract"=>{},
                    _=>continue
                }
                let decl = n
                    .parent
                    .filter(|p| s.node(*p).kind == "Declaration")
                    .ok_or_else(|| {
                        Error::at(
                            s,
                            n.span,
                            "contract requires an ordinary package-level proc.",
                        )
                    })?;
                let contract = parse(s, decl)?;
                specs.push((Ref { file, node: decl }, contract));
            }
        }
    }
    if specs.is_empty() && !r.sources.iter().any(concurrent::imports) {
        return Ok(None);
    }
    let prev = r.begin_symbol_queries();
    let result = check(r, specs, collect, checked_fns, plan);
    r.end_symbol_queries(prev);
    result
}

#[derive(Clone, Copy)]
enum Use {
    Alias(Ref),
    Call(Ref, Ref),
    Escape(Ref),
}

fn usage(s: &Source, at: Ref) -> Use {
    let here = |node| Ref { node, ..at };
    let mut x = at.node;
    while let Some(p) = s.node(x).parent {
        match s.node(p).kind.as_str() {
            "Paren" => x = p,
            "FieldValue" if s.role(p, "value") == Some(x) => x = p,
            "Field" if s.role(p, "type") == Some(x) => {
                if let Some(proc) = s.ancestors(p).find(|a| s.node(*a).kind == "Procedure") {
                    if let Some(decl) = s.node(proc).parent {
                        return Use::Call(here(decl), at);
                    }
                }
                break;
            }
            "Declaration"
                if !s.node(p).mutable
                    && !s.node(p).immutable
                    && s.group(p, "values") == [x]
                    && s.group(p, "names").len() == 1 =>
            {
                return Use::Alias(here(p))
            }
            // A local callback with an explicit interface must be checked
            // even if it is never called. Initializers and every assignment
            // are verified by the enclosing body's flow proof.
            "Declaration"
                if s.role(p, "type").is_some()
                    && (s.role(p, "type") == Some(x) || s.group(p, "values") == [x]) =>
            {
                if let Some(proc) = s.ancestors(p).find(|a| s.node(*a).kind == "Procedure") {
                    return Use::Call(here(s.node(proc).parent.unwrap_or(proc)), at);
                }
                break;
            }
            "Assignment" if s.group(p, "rhs") == [x] => {
                if let Some(proc) = s.ancestors(p).find(|a| s.node(*a).kind == "Procedure") {
                    return Use::Call(here(s.node(proc).parent.unwrap_or(proc)), at);
                }
                break;
            }
            "Call" => {
                if let Some(proc) = s.ancestors(p).find(|a| s.node(*a).kind == "Procedure") {
                    if let Some(d) = s.node(proc).parent.filter(|d| {
                        s.node(*d).kind == "Declaration"
                            && s.role(proc, "body")
                                .is_some_and(|b| s.node(b).span.contains(s.node(p).span))
                    }) {
                        return Use::Call(here(d), here(p));
                    }
                }
                break;
            }
            _ => break,
        }
    }
    Use::Escape(at)
}

fn check(
    r: &mut Resolver<'_>,
    specs: Vec<(Ref, Contract)>,
    collect: bool,
    checked_fns: Option<&crate::fnsafety::Proofs>,
    plan: Option<&crate::evaluation::Plan>,
) -> Result<Option<Box<ContractSites>>> {
    let mut procedures = HashMap::new();
    let mut names = HashSet::new();
    for symbol in r.symbols.iter() {
        if !symbol.constant || symbol.parameter || symbol.result {
            continue;
        }
        let decl = symbol.reference;
        let s = &r.sources[decl.file];
        let Some(value) = symbol.value else { continue };
        if s.excluded || s.shared_native || s.node(decl.node).kind != "Declaration" {
            continue;
        }
        if matches!(s.node(value).kind.as_str(), "Procedure" | "ProcedureType")
            && s.group(decl.node, "names").len() == 1
        {
            procedures.insert(
                decl,
                Ref {
                    node: value,
                    ..decl
                },
            );
        }
        names.insert(symbol.name.clone());
    }
    // An evaluation helper retains the original syntax trees but only has fn
    // proofs for its emitted slice. Follow the same slice when walking uses
    // backwards, including aliases. The outer build still checks every caller.
    let mut uses: HashMap<Ref, Vec<Use>> = HashMap::new();
    for (file, s) in r.sources.iter().enumerate() {
        if s.excluded || s.shared_native {
            continue;
        }
        let bindings = source_uses::names(s);
        for (i, node) in s.nodes.iter().enumerate() {
            let id = NodeId(i);
            let at = Ref { file, node: id };
            if !matches!(node.kind.as_str(), "Ident" | "Selector")
                || bindings.contains(&id)
                || !names.contains(s.text(s.role(id, "field").unwrap_or(id)))
                || plan.is_some_and(|p| !p.emits(s, id))
                || node.kind == "Ident" && source_uses::field_label(r, at)
                || !r.active_definition(at)
            {
                continue;
            }
            if let Some(symbol) = r.symbol(at) {
                uses.entry(r.symbols[symbol].reference)
                    .or_default()
                    .push(usage(s, at));
            }
        }
    }
    let folded = values::Folded::default();
    let mut coverage = Coverage { local: collect.then(Box::default), ..Coverage::default() };
    let mut shapes = values::Shapes::new(r, &folded);
    let mut proof = Proof {
        r,
        procedures: &procedures,
        checked_fns,
        shapes: &mut shapes,
        summaries: HashMap::new(),
        induction: HashMap::new(),
        coverage: &mut coverage,
        conflicts: HashMap::new(),
        gap: None,
        cause: None,
        mode: ContractMode::Body,
        // Check every explicit contract with the same rules as vet. Whether
        // an unrelated declaration uses .take must not change which results,
        // calls or ownership states a procedure can express.
        transfers: true,
        site: None,
    };
    let mut queue = VecDeque::new();
    let mut checked = HashSet::new();
    for (decl, c) in specs {
        let s = &r.sources[decl.file];
        let Some(&p) = procedures.get(&decl) else {
            return Err(Error::at(
                s,
                s.node(c.item).span,
                "contract: Cannot resolve the annotated procedure.",
            ));
        };
        *proof.shapes = values::Shapes::new(r, &folded);
        let summary = proof.required(
            p,
            Ref {
                node: c.item,
                ..decl
            },
        )?;
        c.check(r, p, &summary)?;
        queue.push_back(decl);
        checked.insert(decl);
    }
    // The worker API has implicit contracts. Prove every direct caller,
    // even when this package contains no user-authored attributes.
    for (decl, site) in concurrent::callers(r, plan)? {
        if !checked.insert(decl) {
            continue;
        }
        let Some(&p) = procedures.get(&decl) else {
            return Err(Error::at(
                &r.sources[site.file],
                r.sources[site.file].node(site.node).span,
                "contract: Use a package-level procedure for worker operations.",
            ));
        };
        *proof.shapes = values::Shapes::new(r, &folded);
        let mut callback_failure = None;
        if concurrent::member(r, site).as_deref() == Some("partition")
            && scalar::closed_partition(r, p, &procedures, proof.shapes, &mut callback_failure)
        {
            continue;
        }
        // A failed specialized attempt must never reject a valid general
        // proof. Only use its location if the general proof has no reason.
        let summary = proof.required(p, site).map_err(|fallback| {
            if proof.gap.is_some() || proof.shapes.exhausted.is_some() || proof.conflicts.contains_key(&p) {
                return fallback;
            }
            let Some((bad, reason)) = callback_failure else { return fallback };
            let src = &r.sources[bad.file];
            let mut error = Error::at(src, src.node(bad.node).span, format!("contract: {reason}"));
            let caller = &r.sources[site.file];
            let call = caller.node(site.node).parent
                .filter(|&n| caller.role(n, "callee") == Some(site.node)).unwrap_or(site.node);
            if site.file != bad.file || !caller.node(call).span.contains(src.node(bad.node).span) {
                related(&mut error, caller, call, "The partition borrows its storage for this call.");
            }
            error
        })?;
        if summary.params.iter().any(|(_, k, _)| *k != Kind::Plain)
            || !matches!(summary.output, Output::Plain | Output::Unit)
        {
            queue.push_back(decl);
        }
    }
    proof.mode = ContractMode::Caller;
    while let Some(decl) = queue.pop_front() {
        let Some(entries) = uses.get(&decl) else {
            continue;
        };
        for &edge in entries {
            let msg="contract: This use requires a direct call or a constant procedure alias. An indirect or escaping target cannot establish the caller's ownership obligations.";
            match edge {
                Use::Escape(at) => {
                    let s = &r.sources[at.file];
                    return Err(Error::at(s, s.node(at.node).span, msg));
                }
                Use::Alias(alias) => {
                    if checked.insert(alias) {
                        queue.push_back(alias)
                    }
                }
                Use::Call(caller, site) => {
                    if !checked.insert(caller) {
                        continue;
                    }
                    let s = &r.sources[caller.file];
                    let Some(&p) = procedures.get(&caller) else {
                        return Err(Error::at(s, s.node(site.node).span, msg));
                    };
                    *proof.shapes = values::Shapes::new(r, &folded);
                    let summary = proof.required(p, site)?;
                    // Stop at a wrapper that closes all storage internally.
                    if summary.params.iter().any(|(_, k, _)| *k != Kind::Plain)
                        || matches!(
                            summary.output,
                            Output::Owned
                                | Output::From(..)
                                | Output::Tuple(..)
                                | Output::Record(..)
                        )
                    {
                        queue.push_back(caller);
                    }
                }
            }
        }
    }
    if proof.summaries.values().any(Option::is_none) {
        return Ok(None);
    }
    Ok(coverage.local)
}

impl Proof<'_, '_, '_> {
    fn required(&mut self, p: Ref, anchor: Ref) -> Result<Rc<Summary>> {
        self.gap = None;
        self.cause = None;
        self.site = None;
        if let Some(summary) = self.summary(p, 0) {
            return Ok(summary);
        }
        let s = &self.r.sources[p.file];
        let name = s
            .node(p.node)
            .parent
            .and_then(|n| s.group(n, "names").first())
            .map_or("proc", |n| s.text(*n));
        let role = if self.mode == ContractMode::Body {
            "body of"
        } else {
            "caller's ownership in"
        };
        let (site, reason) = if let Some(&(node, reason)) = self.conflicts.get(&p) {
            (Ref { node, ..p }, reason)
        } else if let Some(gap) = self.gap {
            gap
        } else if let Some((site, _)) = self.shapes.exhausted {
            (site,"The ownership proof reached its work or depth limit. Split the procedure into smaller helpers.")
        } else {
            (self.site.unwrap_or(anchor),"This operation or signature is outside the checked ownership rules. Use a direct helper with explicit slice ownership.")
        };
        let src = &self.r.sources[site.file];
        let mut error = Error::at(
            src,
            src.node(site.node).span,
            format!("contract: Cannot verify the {role} '{name}'. {reason}"),
        );
        if let Some((_, prior)) = self.cause.filter(|(use_site, prior)| *use_site == site && *prior != site) {
            related(&mut error, &self.r.sources[prior.file], prior.node,
                "This operation can release or transfer the underlying storage. Finish using all views first.");
        }
        Err(error)
    }
}
