//! Compositional proof for ordinary procedures. Contracts refer to parameter
//! numbers, never a caller's storage ids. Only a completed body earns a
//! summary. An unsupported operation leaves the original verdict in charge.
use super::*;
use crate::semantics::{Substitutions, Type};
use std::rc::Rc;
#[path = "memory_aggregate.rs"]
mod aggregate;
#[path = "memory_product.rs"]
mod product;
#[path = "memory_borrow.rs"]
mod borrow;
#[path = "memory_concurrent.rs"]
mod concurrent;
#[path = "memory_interfaces.rs"]
mod interfaces;
use aggregate::Pack;
#[path = "memory_claim.rs"]
pub(crate) mod claim;
#[path = "memory_ownership_flow.rs"]
mod flow;
#[path = "memory_transfer_contract.rs"]
mod transfer;
use borrow::Loan;
#[path = "memory_ownership_rules.rs"]
mod rules;
use flow::{Edge, Exit};
use transfer::{Destination, Fill, Guard, Place};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Synchronized(interfaces::Ticket),
    Record(Ref),
    Callback(Ref),
    Tuple(Ref),
    Plain,
    Buffer,
    Rows,
    Destination(Destination),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rows {
    Empty,
    Full,
    Drained,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct View {
    id: usize,
    whole: bool,
    loan: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    Ticket(View, interfaces::Ticket),
    Snapshot(View, usize),
    Pack(usize),
    Callback(Ref),
    Unit,
    Plain,
    Buffer(View),
    Pointer(usize),
    Flag(Guard),
    Truth(bool),
    Count(Ref),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Output {
    Record(Ref, Vec<(String, Output)>),
    Tuple(Vec<Output>),
    Unit,
    Plain,
    From(Vec<usize>, bool),
    Owned,
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
struct Effect {
    // The helper lends this argument to a thread. A separate formal
    // cannot secretly write to the same storage while that loan is live.
    scoped_read: bool,
    read: bool,
    write: bool,
    exclusive: bool,
    consume: bool,
    drain: bool,
    // At a call boundary: consumption on this boolean outcome only,
    // optionally into a destination formal or back to the caller.
    when: Option<bool>,
    owner: Option<usize>,
    forwarded: bool,
}

struct Summary {
    paths: Vec<(usize, String)>,
    params: Vec<(Ref, Kind, Effect)>,
    output: Output,
    selection: Option<borrow::Selection>,
}

#[derive(Clone)]
struct Object {
    // The source pack is used solely as a type layout for independent
    // snapshots. It need not remain live after create_copy returns.
    payload: Option<usize>,
    graph_cell: bool,
    listening: bool,
    pending_results: usize,
    param: Option<usize>,
    obligation: Option<Ref>,
    // A source link for diagnostics only. Authority is decided by the
    // current ownership state even if this operation was conditional.
    release_site: Option<Ref>,
    local_array: bool,
    dynamic: bool,
    rows: Option<Rows>,
    // A conditional release is never authority to access the object.
    // Only the opposite arm of the identical, unchanged scalar can use it.
    released_when: Option<Guard>,
    place: Option<Place>,
    effect: Effect,
}

#[derive(Default, Clone)]
struct State {
    packs: Vec<Rc<Pack>>,
    names: HashMap<usize, Value>,
    named_result: Option<usize>,
    named_value: Option<Value>,
    products: Vec<usize>,
    tuple: bool,
    objects: Vec<Object>,
    loans: Vec<Loan>,
    jobs: Vec<concurrent::Borrow>,
}

impl State {
    fn new_object(&mut self, param: Option<usize>) -> View {
        let id = self.objects.len();
        self.objects.push(Object {
            param,
            obligation: None,
            release_site: None,
            payload: None,
            graph_cell: false,
            listening: false,
            pending_results: 0,
            local_array: false,
            dynamic: false,
            rows: None,
            released_when: None,
            place: None,
            effect: Effect::default(),
        });
        View {
            id,
            whole: true,
            loan: None,
        }
    }

    // A loan rooted at a collection is a row or a view into a row.
    // A whole collection is the only value that can discharge a drain.
    fn collection(&self, v: View) -> Option<Rows> {
        if v.loan.is_some() { None } else { self.objects[v.id].rows }
    }

    fn touch(&mut self, v: View, effect: Effect) -> Option<()> {
        if effect.write && !self.permits_worker_access(v, true) {
            return None;
        }
        self.access(v, effect.exclusive, effect.consume)?;
        if let Some(index) = v.loan {
            if effect.drain {
                return None;
            }
            for &root in self.loans[index].roots.iter() {
                let o = &mut self.objects[root];
                o.effect.read |= effect.read;
                o.effect.scoped_read |= effect.scoped_read;
                o.effect.write |= effect.write;
                o.effect.exclusive |= effect.exclusive;
            }
            return Some(());
        }
        let object = self.objects.get_mut(v.id)?;
        object.effect.exclusive |= effect.exclusive;
        if let Some(place) = object.place {
            if place.kind == Destination::Slot && place.fill != Fill::Full {
                return None;
            }
        }
        if effect.drain {
            if object.rows != Some(Rows::Full) {
                return None;
            }
            object.rows = Some(Rows::Drained);
            object.effect.drain = true;
        }
        if effect.consume
            && object.rows == Some(Rows::Full)
            && !object.place.is_some_and(|p| p.fill == Fill::Empty)
        {
            return None;
        }
        object.effect.read |= effect.read;
        object.effect.scoped_read |= effect.scoped_read;
        object.effect.write |= effect.write;
        object.effect.consume |= effect.consume;
        Some(())
    }

    fn prior_release(&self, at: Ref, v: View) -> Option<(Ref, Ref)> {
        self.roots(&v).iter().find_map(|&root| {
            let owner = self.objects.get(root)?;
            if !owner.effect.consume && owner.released_when.is_none() {
                return None;
            }
            Some((at, owner.release_site?))
        })
    }

    fn read(&mut self, v: View) -> Option<()> {
        self.touch(
            v,
            Effect {
                read: true,
                ..Effect::default()
            },
        )
    }

    fn release(&mut self, v: View) -> Option<()> {
        self.touch(
            v,
            Effect {
                consume: true,
                ..Effect::default()
            },
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ContractMode {
    Vet,
    Body,
    Caller,
    Worker,
}

struct Proof<'b, 'a, 's> {
    r: &'a Resolver<'s>,
    procedures: &'a HashMap<Ref, Ref>,
    checked_fns: Option<&'b crate::fnsafety::Proofs>,
    shapes: &'b mut values::Shapes<'a, 's>,
    summaries: HashMap<Ref, Option<Rc<Summary>>>,
    // Only back edges on the current proof stack may use these bounds.
    // A failed member aborts the root proof, including its cached callees.
    induction: HashMap<Ref, Rc<Summary>>,
    coverage: &'b mut Coverage,
    // A recursive view may fail while summarizing a dependency before
    // its own audit. Preserve the exact failed edge for the declaration.
    conflicts: HashMap<Ref, (NodeId, &'static str)>,
    gap: Option<(Ref, &'static str)>,
    cause: Option<(Ref, Ref)>,
    mode: ContractMode,
    transfers: bool,
    site: Option<Ref>,
}

pub(super) fn verify<'a, 's>(
    r: &'a Resolver<'s>,
    main: Ref,
    procedures: &'a HashMap<Ref, Ref>,
    shapes: &mut values::Shapes<'a, 's>,
    coverage: &mut Coverage,
    reason: &mut Option<Event>,
    shared: bool,
    proofs: Option<&crate::fnsafety::Proofs>,
) -> bool {
    let contracted = claim::present(r.sources);
    let mut proof = Proof {
        r,
        procedures,
        // A checked fn can establish the result layout for a contracted
        // caller. Still prove every proc body and every live argument here.
        checked_fns: proofs.filter(|_| contracted),
        shapes,
        summaries: HashMap::new(),
        induction: HashMap::new(),
        coverage,
        conflicts: HashMap::new(),
        gap: None,
        cause: None,
        mode: ContractMode::Vet,
        transfers: shared || contracted,
        site: None,
    };
    let ok = proof
        .summary(main, 0)
        .is_some_and(|s| s.params.is_empty() && s.output == Output::Unit);
    if !ok {
        if let Some((site, message)) = proof.gap {
            *reason = Some(Event::at(r, site, message));
        } else if let Some((site, limit)) = proof.shapes.exhausted {
            *reason = Some(Event::limit(r, site, limit, &[], false));
        }
    }
    coverage.cleanup_complete = ok;
    ok
}

impl Proof<'_, '_, '_> {
    // Tentative until the entire proof from main closes, including
    // every owner retained in a destination and every normal exit.
    fn cover_allocation(&mut self, x: Ref) {
        if let Some(local) = &mut self.coverage.local { local.allocated.insert(x); }
        self.coverage.reclaimed.observe(x, true);
    }

    fn step(&mut self, at: Ref, d: usize) -> Option<()> {
        self.site = Some(at);
        self.shapes.step(at, d).then_some(())
    }
    fn kind(&self, t: Ref) -> Option<Kind> {
        if values::number(self.r, t) {
            return Some(Kind::Plain);
        }
        let s = &self.r.sources[t.file];
        let n = s.node(t.node);
        if self.transfers && n.kind == "PointerType" && n.op.is_empty() {
            let elem = Ref {
                node: s.role(t.node, "elem")?,
                ..t
            };
            return self.destination(elem).map(Kind::Destination);
        }
        if n.kind == "ArrayType" && n.op.is_empty() && s.role(t.node, "len").is_none() {
            let elem = Ref {
                node: s.role(t.node, "elem")?,
                ..t
            };
            if s.node(elem.node).kind == "ArrayType"
                && s.node(elem.node).op.is_empty()
                && s.role(elem.node, "len").is_none()
                && (values::number(
                    self.r,
                    Ref {
                        node: s.role(elem.node, "elem")?,
                        ..t
                    },
                ) || self.transfers && self.generic_buffer(elem))
            {
                return Some(Kind::Rows);
            }
            let mut remaining = values::WORK_LIMIT;
            if values::number(self.r, elem)
                || self.transfers
                    && (self.generic_buffer(t)
                        || self.inline_element(elem, 0, &mut remaining).is_some())
            {
                return Some(Kind::Buffer);
            }
        }
        if self.transfers && matches!(n.kind.as_str(), "Ident" | "Selector" | "Call") {
            if let Some(kind) = concurrent::handle_type(self.r, t) {
                return Some(Kind::Synchronized(kind));
            }
            let def = self.type_definition(t)?;
            let src = &self.r.sources[def.file];
            if matches!(src.node(def.node).kind.as_str(), "StructType" | "Call") {
                return Some(Kind::Record(def));
            }
            if claim::marked(src, src.node(def.node).parent?) {
                return Some(Kind::Callback(def));
            }
        }
        None
    }

    fn summary(&mut self, p: Ref, d: usize) -> Option<Rc<Summary>> {
        self.step(p, d)?;
        if let Some(hit) = self.summaries.get(&p) {
            return hit.clone();
        }
        self.summaries.insert(p, None);
        let result = self.summarize(p, d);
        self.induction.remove(&p);
        result
    }

    // Only scalar and flat slice slots can cross this boundary. In particular
    // an alias or a substitution must not hide an additional layer of owners.
    fn fn_slot(&mut self, mut ty: Ref, bindings: &Substitutions, mut d: usize) -> Option<Kind> {
        let mut slice = false;
        loop {
            let s = &self.r.sources[ty.file];
            let n = s.node(ty.node);
            if values::number(self.r, ty) {
                break;
            }
            self.step(ty, d)?;
            d += 1;
            if !bindings.is_empty() && matches!(n.kind.as_str(), "PolyType" | "Ident") {
                if let Some(t) = self.r.bound_type(ty, bindings) {
                    let scalar = |t: &Type| {
                        matches!(t, Type::Scalar { name, .. } if name == "bool" || t.numeric())
                    };
                    if scalar(t) {
                        break;
                    }
                    return match t {
                        Type::Slice(elem) if !slice && scalar(elem) => Some(Kind::Buffer),
                        _ => None,
                    };
                }
            }
            ty = match n.kind.as_str() {
                "ArrayType" if !slice && n.op.is_empty() && s.role(ty.node, "len").is_none() => {
                    slice = true;
                    Ref { node: s.role(ty.node, "elem")?, ..ty }
                }
                "Ident" | "Selector" => {
                    let sym = &self.r.symbols[self.r.symbol(ty)?];
                    if !sym.constant || sym.immutable || sym.parameter || sym.result {
                        return None;
                    }
                    Ref { node: sym.value?, ..sym.reference }
                }
                _ => return None,
            };
        }
        Some(if slice { Kind::Buffer } else { Kind::Plain })
    }

    // Require an actual checked instance. A signature or a proof for the
    // same declaration with different substitutions is insufficient.
    fn checked_fn_summary(
        &mut self, p: Ref, sig: NodeId, bindings: &Substitutions, d: usize,
    ) -> Option<Rc<Summary>> {
        if !self.checked_fns?.instances.get(&p)?.contains(bindings) {
            return None;
        }
        let s = &self.r.sources[p.file];
        let at = |node| Ref { node, ..p };
        if self.mode == ContractMode::Vet && s.text(p.node).contains('#') {
            return None;
        }
        let mut params = Vec::new();
        for &field in &s.node(s.role(sig, "params")?).children {
            let n = s.node(field);
            if n.kind != "Field" || s.role(field, "default").is_some()
                || n.data["variadic"] == true || n.data["using_field"] == true
                || !s.group(field, "attributes").is_empty()
            {
                return None;
            }
            let kind = self.fn_slot(at(s.role(field, "type")?), bindings, d + 1)?;
            let names = s.group(field, "names");
            if names.is_empty() {
                return None;
            }
            for &name in names {
                self.step(at(name), d + 1)?;
                let effect = Effect { read: kind == Kind::Buffer, ..Effect::default() };
                params.push((at(name), kind, effect));
            }
        }
        // fn promotion gives each returned occurrence independent storage,
        // including repeated whole owners. This is specific to a checked fn.
        // A subsequent shallow assignment in the caller still shares an id.
        let mut first = None;
        let mut product = Vec::new();
        for &field in &s.node(s.role(sig, "results")?).children {
            if s.node(field).kind != "Field"
                || s.role(field, "default").is_some()
                || !s.group(field, "attributes").is_empty()
            {
                return None;
            }
            let kind = self.fn_slot(at(s.role(field, "type")?), bindings, d + 1)?;
            for _ in 0..s.group(field, "names").len().max(1) {
                let next = match kind {
                    Kind::Buffer => Output::Owned,
                    Kind::Plain => Output::Plain,
                    _ => return None,
                };
                if first.is_none() && product.is_empty() {
                    first = Some(next);
                } else {
                    self.step(at(field), d + 1)?;
                    product.extend(first.take());
                    product.push(next);
                }
            }
        }
        let output = match first {
            Some(slot) => slot,
            None if !product.is_empty() => Output::Tuple(product),
            None => return None,
        };
        Some(Rc::new(Summary { params, paths: vec![], output, selection: None }))
    }

    fn fn_gap(&mut self, site: Ref) {
        if self.mode != ContractMode::Vet && self.checked_fns.is_some() && self.shapes.exhausted.is_none() {
            self.gap = Some((site, "Cannot reuse this fn proof at an ownership boundary. Use a directly checked specialization with scalar or flat numeric slice inputs and results, without default arguments."));
        }
    }

    fn summarize(&mut self, p: Ref, d: usize) -> Option<Rc<Summary>> {
        let s = &self.r.sources[p.file];
        let at = |node| Ref { node, ..p };
        if s.node(p.node).kind == "ProcedureType" {
            let summary = Rc::new(self.callback_signature(p, d)?);
            self.summaries.insert(p, Some(summary.clone()));
            return Some(summary);
        }
        let sig = s.role(p.node, "type")?;
        let body = s.role(p.node, "body")?;
        if s.thor && s.node(p.node).data["pure"] == true {
            let result = self.checked_fn_summary(p, sig, &Substitutions::new(), d);
            if let Some(summary) = &result {
                self.summaries.insert(p, Some(summary.clone()));
            } else {
                self.fn_gap(p);
            }
            return result;
        }
        if !s.thor
            || has_directive(s.text(body), &[])
            || s.text(p.node).contains('#')
                && crate::diagnosticcleanup::tokens(s.text(p.node))
                    .windows(2)
                    .any(|pair| pair[0] == "#" && !matches!(pair[1], "ro" | "mut"))
        {
            return None;
        }
        let mut state = State::default();
        let mut params = vec![];
        for &f in s.node(s.role(sig, "params")?).children.iter() {
            let n = s.node(f);
            if n.kind != "Field"
                || s.role(f, "default").is_some()
                || n.data["variadic"] == true
                || n.data["using_field"] == true
                || !s.group(f, "attributes").is_empty()
            {
                return None;
            }
            let kind = self.kind(at(s.role(f, "type")?))?;
            for &name in s.group(f, "names") {
                self.step(at(name), d + 1)?;
                let arg = match kind {
                    Kind::Synchronized(k) => {
                        let v = state.new_object(Some(params.len()));
                        self.describe_handle(at(s.role(f, "type")?), v, &mut state, d + 1)?;
                        Value::Ticket(View { whole: false, ..v }, k)
                    }
                    Kind::Record(_) => Value::Unit,
                    Kind::Callback(t) => {
                        self.summary(t, d + 1)?;
                        Value::Callback(t)
                    }
                    Kind::Tuple(_) => return None,
                    Kind::Plain => Value::Flag(Guard::name(self.r.symbol(at(name))?)),
                    Kind::Rows => {
                        let v = state.new_object(Some(params.len()));
                        state.objects[v.id].rows = Some(Rows::Full);
                        Value::Buffer(v)
                    }
                    Kind::Buffer => Value::Buffer(state.new_object(Some(params.len()))),
                    Kind::Destination(dest) => {
                        let v = state.new_object(Some(params.len()));
                        state.objects[v.id].place = Some(Place::empty(dest));
                        Value::Pointer(v.id)
                    }
                };
                state.names.insert(self.r.symbol(at(name))?, arg);
                params.push((at(name), kind, Effect::default()));
            }
        }
        let mut paths = vec![];
        for i in 0..params.len() {
            let (name, kind, _) = params[i];
            if let Kind::Record(ty) = kind {
                let v =
                    self.formal_record(ty, &mut state, i, "", &mut params, &mut paths, d + 1)?;
                state.names.insert(self.r.symbol(name)?, v);
            }
        }
        let mut boolean = false;
        let mut named = None;
        let out = if let Some(fields) = s.role(sig, "results") {
            if s.node(fields).children.len() > 1
                || s.node(fields)
                    .children
                    .first()
                    .is_some_and(|&f| s.group(f, "names").len() > 1)
            {
                Some(Kind::Tuple(at(fields)))
            } else {
                let [field] = s.node(fields).children.as_ref() else {
                    return None;
                };
                let ty = at(s.role(*field, "type")?);
                boolean = self.transfers && self.r.native_builtin(ty, "bool");
                if s.role(*field, "default").is_some() || !s.group(*field, "attributes").is_empty()
                {
                    return None;
                }
                match s.group(*field, "names") {
                    [] => (),
                    [n] if s.text(*n) == "_" => (),
                    [_] if matches!(self.kind(ty), Some(Kind::Record(_))) => (),
                    [n] if self.transfers && self.kind(ty) == Some(Kind::Buffer) => {
                        let key = self.r.symbol(at(*n))?;
                        named = Some(key);
                        // An unassigned result is a vacant slot, never a live
                        // owner. The same join rule as for a local slice can
                        // then align two independent fresh initializations.
                        let slot = state.new_object(None);
                        state.objects[slot.id].place = Some(Place::empty(Destination::Slot));
                        state.names.insert(key, Value::Buffer(slot));
                    }
                    [n] if boolean => {
                        named = Some(self.r.symbol(at(*n))?);
                    }
                    _ => return None,
                }
                Some(self.kind(ty)?)
            }
        } else {
            None
        };
        state.named_result = named;
        if self.transfers && matches!(out, Some(Kind::Tuple(_) | Kind::Record(_))) {
            self.result_slots(&mut state, at(s.role(sig, "results")?), matches!(out,Some(Kind::Tuple(_))), d+1)?;
        }
        if self.transfers && matches!(out, None | Some(Kind::Plain)) {
            if let Some(decl) = s.node(p.node).parent.filter(|&n| claim::marked(s, n)) {
                if let Some(bound) = self.recursion_bound(p, decl, &params, &paths, out) {
                    self.induction.insert(p, Rc::new(bound));
                }
            }
        }
        let mut exits = Vec::new();
        if out == Some(Kind::Buffer)
            && claim::marked(s, s.node(p.node).parent?)
            && self.recursive_tail(p, at(body), d)?
        {
            let v = self.inductive_view(p, at(body), &params, &mut state, d + 1)?;
            exits.push(Exit {
                at: at(body),
                edge: Edge::Return(v),
                state,
            });
        } else if self.flow(at(body), &mut state, d + 1, &mut exits)? {
            exits.push(Exit {
                at: at(body),
                edge: Edge::Return(Value::Unit),
                state,
            });
        }
        let first_exit = exits.first()?.at;
        let mut combined = None;
        for exit in exits {
            let Edge::Return(result) = exit.edge else {
                return None;
            };
            let mut path = params.clone();
            let output =
                self.project_exit(p, at(body), exit.state, result, out, boolean, &mut path)?;
            self.merge_exit(&mut combined, first_exit, path, output, result)?;
        }
        let (mut params, output, _) = combined?;
        if let Some(decl) = s.node(p.node).parent {
            for i in claim::exclusive(s, decl)? {
                params.get_mut(i)?.2.exclusive = true;
            }
        }
        self.coverage.checked(p);
        let selection = if matches!(&output,Output::From(indices,_) if indices.len()>1) {
            self.selection(at(body), &params)
        } else {
            None
        };
        let summary = Rc::new(Summary {
            paths,
            params,
            output,
            selection,
        });
        self.summaries.insert(p, Some(summary.clone()));
        Some(summary)
    }

    fn project_value(
        &mut self,
        p: Ref,
        body: Ref,
        state: &mut State,
        returned: Value,
        out: Option<Kind>,
        transferred: &mut HashSet<usize>,
        d: usize,
    ) -> Option<Output> {
        let s = &self.r.sources[p.file];

        let output = match (returned, out) {
            (Value::Pack(idx), Some(Kind::Record(ty))) => {
                let pack = state.packs.get(idx)?.clone();
                if !self.same_record(pack.ty?, ty) || pack.dynamic {
                    return None;
                }
                let mut items = Vec::with_capacity(pack.items.len());
                for (name, value) in &pack.items {
                    self.step(body, d + 1)?;
                    let kind = match *value {
                        Value::Pack(i) => Kind::Record(state.packs[i].ty?),
                        Value::Buffer(_) => Kind::Buffer,
                        v if v.scalar() => Kind::Plain,
                        _ => return None,
                    };
                    let leaf =
                        self.project_value(p, body, state, *value, Some(kind), transferred, d + 1)?;
                    items.push((name.clone(), leaf))
                }
                items.sort_by(|a, b| a.0.cmp(&b.0));
                Output::Record(ty, items)
            }
            (Value::Pack(idx), Some(Kind::Tuple(fields))) => {
                let group = state.packs.get(idx)?.clone();
                if group.ty.is_some() {
                    return None;
                }
                let kinds = self.result_kinds(fields)?;
                if kinds.len() != group.items.len() {
                    return None;
                }
                let mut outputs = vec![];
                for ((_, v), kind) in group.items.iter().zip(kinds) {
                    outputs.push(self.project_value(
                        p,
                        body,
                        state,
                        *v,
                        Some(kind),
                        transferred,
                        d + 1,
                    )?);
                }
                Output::Tuple(outputs)
            }
            (v, Some(Kind::Plain)) if v.scalar() => Output::Plain,
            (Value::Unit, None) => Output::Unit,
            (Value::Buffer(v), Some(Kind::Buffer)) => {
                if state.touch(v, Effect::default()).is_none() {
                    self.gap = Some((
                        body,
                        "The returned view refers to storage released before this procedure exits.",
                    ));
                    return None;
                }
                if state.objects[v.id].rows.is_some() {
                    return None;
                }
                if let Some(index) = v.loan {
                    let mut roots = state.loans[index]
                        .roots
                        .iter()
                        .map(|&id| state.objects[id].param)
                        .collect::<Option<Vec<_>>>()?;
                    roots.sort_unstable();
                    Output::From(roots, false)
                } else {
                    match state.objects[v.id].param {
                        Some(i)
                            if self.transfers && v.whole && claim::takes_result(s, p.node, i) =>
                        {
                            if !transferred.insert(v.id) {
                                self.gap = Some((body, "Two results cannot transfer the same owner."));
                                return None;
                            }
                            state.objects[v.id].effect.consume = true;
                            state.objects[v.id].effect.forwarded = true;
                            Output::Owned
                        }
                        Some(i) => Output::From(
                            vec![i],
                            v.whole
                                && !s
                                    .node(p.node)
                                    .parent
                                    .is_some_and(|decl| claim::marked(s, decl)),
                        ),
                        None if v.whole => {
                            if state.objects[v.id].dynamic || state.objects[v.id].local_array {
                                return None;
                            }
                            if !transferred.insert(v.id) {
                                self.gap =
                                    Some((body, "Two results cannot transfer the same owner."));
                                return None;
                            }
                            Output::Owned
                        }
                        _ => return None,
                    }
                }
            }
            _ => return None,
        };

        Some(output)
    }

    fn project_exit(
        &mut self,
        p: Ref,
        body: Ref,
        mut state: State,
        returned: Value,
        out: Option<Kind>,
        boolean: bool,
        params: &mut [(Ref, Kind, Effect)],
    ) -> Option<Output> {
        let mut transferred = HashSet::new();
        let output = self.project_value(p, body, &mut state, returned, out, &mut transferred, 0)?;
        for (id, object) in state.objects.iter().enumerate() {
            if let Some(i) = object.param {
                let mut effect = object.effect;
                if let Some(g) = object.released_when {
                    let Value::Flag(result) = returned else {
                        self.gap=Some((body,"The ownership transfer depends on a condition that is not proved by the returned flag."));
                        return None;
                    };
                    if !boolean || result.key != g.key {
                        self.gap=Some((body,"The returned flag must identify exactly when ownership was transferred."));
                        return None;
                    }
                    effect.consume = true;
                    effect.when = Some(g.positive == result.positive);
                }
                params[i].2 = effect
            } else if object.released_when.is_some() {
                self.gap=Some((object.obligation.unwrap_or(body),"Ownership is conditional here. Test the returned flag and release or transfer the input on the path that keeps it."));
                return None;
            } else if object.vacant_slot() {
                continue;
            } else if !object.effect.consume && !object.local_array && !transferred.contains(&id) {
                if let Some(origin) = object.obligation {
                    let callee = self.r.sources[origin.file].role(origin.node, "callee")
                        .map(|node| Ref { node, ..origin });
                    let shared = callee.and_then(|at| self.shared_member(at));
                    let worker = callee.and_then(|at| concurrent::member(self.r, at));
                    self.gap = Some((
                        origin,
                        match (shared.as_deref(), worker.as_deref()) {
                            (Some("snapshot"), _) | (_, Some("snapshot")) =>
                                "Call free_snapshot once on every normal exit. Never free individual fields.",
                            (Some("copy_slice"), _) =>
                                "A slice copy is an independent owner. Release it with delete or transfer it.",
                            (Some(_), _) =>
                                "A shared ticket needs shared.release on every exit, including failed acquisitions. A deferred release also works.",
                            (_, Some(_)) =>
                                "Complete each worker and release each acquired handle or returned allocation on every normal exit.",
                            _ if self.r.sources[origin.file].node(origin.node).kind == "Selector" =>
                                "Release or transfer the current field before replacing it, or keep a whole alias and release it on every normal exit.",
                            _ if object.place.is_some() =>
                                "A transfer destination still owns storage. Release the populated slot or drain the rows and release the dynamic list.",
                            _ =>
                                "A returned owner needs cleanup or transfer. Use a scoped binding, delete it, or return the owner.",
                        },
                    ));
                } else if self.mode == ContractMode::Caller {
                    if let Some(local) = &mut self.coverage.local { local.incomplete_cleanup = true; }
                    continue;
                }
                return None;
            }
        }
        Some(output)
    }

    fn call_summary(&mut self, p: Ref, call: Ref, d: usize) -> Option<Rc<Summary>> {
        if let Some(bound) = self.induction.get(&p).cloned() {
            self.step(p, d)?;
            return Some(bound);
        }
        // A generic summary is call-specific. Never publish it under the
        // declaration-only key used for monomorphic procedures.
        if self.checked_fns.is_some_and(|proofs| {
            proofs.instances.contains_key(&p) && !proofs.checked_monomorphic(p)
        })
        {
            self.step(p, d)?;
            let sig = self.r.sources[p.file].role(p.node, "type")?;
            let result = self.shapes.specialization(p, call)
                .and_then(|bindings| self.checked_fn_summary(p, sig, &bindings, d));
            if result.is_none() {
                self.fn_gap(call);
            }
            return result;
        }
        self.summary(p, d)
    }

    fn apply(
        &mut self,
        at: Ref,
        summary: &Summary,
        actuals: &[Value],
        st: &mut State,
        d: usize,
    ) -> Option<Value> {
        let mut expanded;
        let actuals = if !summary.paths.is_empty() {
            expanded = actuals.to_vec();
            for (index, path) in &summary.paths {
                let mut v = *actuals.get(*index)?;
                for key in path.split('.') {
                    v = st.field(v, key)?;
                }
                expanded.push(v);
            }
            expanded.as_slice()
        } else {
            actuals
        };
        if actuals.len() != summary.params.len() {
            return None;
        }
        // Rebind on every call. Repeated borrows can overlap, but a release
        // needs the whole allocation and no other formal can refer to it.
        let mut seen = HashMap::new();
        let conditional = summary.params.iter().any(|(_, _, e)| e.when.is_some());
        for (&(_, kind, effect), &arg) in summary.params.iter().zip(actuals) {
            self.step(at, d)?;
            match (kind, arg) {
                (Kind::Record(ty), Value::Pack(i))
                    if self.same_record(st.packs.get(i)?.ty?, ty) =>
                {
                    ()
                }
                (Kind::Callback(t), Value::Callback(candidate)) => {
                    let real = self.summary(candidate, d + 1)?;
                    let expected = self.summary(t, d + 1)?;
                    if !self.compatible_callback(&expected, &real) {
                        self.gap=Some((at,"Callback ownership does not match its type. Check the input permissions, releases and returned storage."));
                        return None;
                    }
                }
                (Kind::Plain, v) if v.scalar() => (),
                (Kind::Destination(dest), Value::Pointer(id)) => {
                    let obj = st.objects.get(id)?;
                    if obj.place?.kind != dest
                        || obj.effect.consume
                        || obj.released_when.is_some()
                        || seen.insert(id, true).is_some()
                    {
                        self.gap = Some((
                            at,
                            "Use a distinct, live destination for each ownership transfer.",
                        ));
                        return None;
                    }
                }
                (Kind::Synchronized(k), Value::Ticket(v, actual)) if k == actual => {
                    if effect.consume || effect.write || effect.exclusive {
                        return None;
                    }
                    st.read(v)?;
                }
                (Kind::Buffer | Kind::Rows, Value::Buffer(v)) => {
                    if v.whole && st.objects.get(v.id)?.dynamic {
                        return None;
                    }
                    let rows = st.collection(v);
                    if rows != (kind == Kind::Rows).then_some(Rows::Full) {
                        self.gap=Some((at,"This call requires a live collection of independently owned rows. Check initialization and earlier drains."));
                        return None;
                    }
                    let exclusive = effect.consume || effect.drain;
                    // Consumption is sequenced as a standalone statement.
                    // Never assume an evaluation order among sibling arguments.
                    if exclusive
                        && !self.standalone(at)
                        && !(self.transfers && self.transfer_context(at))
                    {
                        // Vet may already have a more specific reason, e.g.
                        // an index helper that invalidates its receiver.
                        if self.mode != ContractMode::Vet {
                            self.gap = Some((
                                at,
                                "Use a transfer as a separate statement, bind its result or test its flag directly.",
                            ));
                        }
                        return None;
                    }
                    let unique = exclusive
                        || effect.exclusive
                        || effect.scoped_read && summary.params.iter().any(|(_, _, e)| e.write);
                    for &id in st.roots(&v) {
                        if seen.insert(id, unique).is_some_and(|old| old || unique) {
                            self.gap=Some((at,"An exclusive or released argument may alias another argument. Pass distinct owners or use a non-exclusive helper."));
                            return None;
                        }
                    }
                    if effect.when.is_some() || effect.owner.is_some() || effect.forwarded {
                        let dest = match effect.owner {
                            Some(i) => {
                                let Value::Pointer(id) = *actuals.get(i)? else {
                                    return None;
                                };
                                Some(id)
                            }
                            None => None,
                        };
                        self.move_value(
                            at,
                            st,
                            v,
                            dest,
                            effect.when.map(|sense| Guard::site(at, sense)),
                        )?;
                        let obj = &mut st.objects[v.id];
                        obj.effect.forwarded |= effect.forwarded;
                        obj.effect.write |= effect.write;
                        obj.effect.read |= effect.read;
                    } else if st.touch(v, effect).is_none() {
                        self.cause = st.prior_release(at, v);
                        self.gap = Some((at, "The helper needs live storage, and a release needs the whole owner. Check earlier cleanup and the source of this view."));
                        return None;
                    } else if effect.consume {
                        st.objects[v.id].release_site = Some(at);
                    }
                }
                _ => return None,
            }
        }
        self.materialize(at, st, summary, actuals, conditional, &summary.output)
    }
    fn materialize(
        &mut self,
        at: Ref,
        st: &mut State,
        summary: &Summary,
        actuals: &[Value],
        conditional: bool,
        output: &Output,
    ) -> Option<Value> {
        Some(match output {
            Output::Record(ty, fields) => {
                let mut items = Vec::with_capacity(fields.len());
                for (key, result) in fields {
                    self.step(at, 1)?;
                    let v = self.materialize(at, st, summary, actuals, false, result)?;
                    items.push((key.clone(), v));
                }
                st.pack(Some(*ty), items)
            }
            Output::Tuple(outputs) => {
                let mut items = vec![];
                for result in outputs {
                    let v = self.materialize(at, st, summary, actuals, false, result)?;
                    items.push((String::new(), v));
                }
                st.pack(None, items)
            }
            Output::Unit => Value::Unit,
            Output::Plain if conditional => Value::Flag(Guard::site(at, true)),
            Output::Plain => Value::Plain,
            Output::Owned => {
                let v = st.new_object(None);
                st.objects[v.id].obligation = Some(at);
                Value::Buffer(v)
            }
            Output::From(indices, whole) => {
                let chosen = summary.selection.and_then(|test| match actuals[test.flag] {
                    Value::Truth(b) => Some(test.on[usize::from(b)]),
                    _ => None,
                });
                let mut sources = Vec::new();
                let mut exclusive = false;
                for &i in indices {
                    if chosen.is_some_and(|only| only != i) {
                        continue;
                    }
                    let Value::Buffer(v) = actuals[i] else {
                        return None;
                    };
                    sources.push(v);
                    exclusive |= summary.params[i].2.exclusive;
                }
                if *whole && !exclusive && sources.len() == 1 {
                    Value::Buffer(sources[0])
                } else {
                    Value::Buffer(st.borrow(&sources, exclusive)?)
                }
            }
        })
    }

    fn plain(&mut self, at: Ref, st: &mut State, d: usize) -> Option<()> {
        self.expr(at, st, d)?.scalar().then_some(())
    }
    fn standalone(&self, x: Ref) -> bool {
        let s = &self.r.sources[x.file];
        s.node(x.node).parent.is_some_and(|p| {
            s.node(p).kind == "ExpressionStatement" && s.role(p, "expr") == Some(x.node)
        })
    }
    fn view(&mut self, at: Ref, st: &mut State, d: usize) -> Option<View> {
        let v = self.header(at, st, d)?;
        st.collection(v).is_none().then_some(v)
    }
    fn header(&mut self, at: Ref, st: &mut State, d: usize) -> Option<View> {
        let Value::Buffer(v) = self.expr(at, st, d)? else {
            return None;
        };
        Some(v)
    }

    // Local slice literals and fixed arrays are borrows. They cannot be
    // released, forwarded as owned results, or returned into the caller.
    fn local_array(&mut self, ty: Ref, st: &mut State, d: usize) -> Option<Value> {
        let s = &self.r.sources[ty.file];
        if s.node(ty.node).kind != "ArrayType"
            || !s.node(ty.node).op.is_empty()
            || !values::number(
                self.r,
                Ref {
                    node: s.role(ty.node, "elem")?,
                    ..ty
                },
            )
        {
            return None;
        }
        if let Some(len) = s.role(ty.node, "len") {
            self.shapes
                .untyped_integer(Ref { node: len, ..ty }, d + 1)?;
        }
        let v = st.new_object(None);
        st.objects[v.id].local_array = true;
        Some(Value::Buffer(View { whole: false, ..v }))
    }

    fn expr(&mut self, x: Ref, st: &mut State, d: usize) -> Option<Value> {
        self.step(x, d)?;
        let s = &self.r.sources[x.file];
        let n = s.node(x.node);
        let at = |node| Ref { node, ..x };
        let child = |key| s.role(x.node, key).map(at);
        let result = match n.kind.as_str() {
            "Ident" if self.r.native_builtin(x, "true") || self.r.native_builtin(x, "false") => {
                if self.transfers {
                    Value::Truth(s.text(x.node) == "true")
                } else {
                    Value::Plain
                }
            }
            "Ident" => {
                let key = self.r.symbol(x)?;
                let v = *st.names.get(&key)?;
                if let Value::Buffer(view) = v {
                    let obj = st.objects.get(view.id)?;
                    if self.transfers && obj.released_when.is_some() {
                        self.cause = st.prior_release(x, view);
                        self.gap = Some((x, "This use requires a live owner. Check the transfer result before using an input or alias after a possible release or transfer."));
                        return None;
                    }
                    if self.transfers && obj.effect.consume {
                        self.cause = st.prior_release(x, view);
                        self.gap = Some((x, "This use requires a live owner. A previous release or transfer invalidated all aliases of this storage."));
                        return None;
                    }
                    if obj
                        .place
                        .is_some_and(|p| p.kind == Destination::Slot && p.fill != Fill::Full)
                    {
                        self.gap=Some((x,"The destination is not known to contain an owner. Check the transfer result first."));
                        return None;
                    }
                    if !st.permits_worker_access(view, false) {
                        self.gap = Some((x, "A worker has exclusive access to this storage. Wait for it before using any alias."));
                        return None;
                    }
                    if st.access(view, false, false).is_none() {
                        self.cause = st.prior_release(x, view);
                        self.gap=Some((x,"This view needs a live owner for every possible source. A release, growth or overlapping exclusive access invalidated the borrow. Finish using the view before that operation."));
                        return None;
                    }
                }
                v
            }
            "Unary" if self.transfers && n.op == "&" => {
                let arg = child("expr")?;
                if s.node(arg.node).kind != "Ident" {
                    return None;
                }
                let Value::Buffer(v) = *st.names.get(&self.r.symbol(arg)?)? else {
                    return None;
                };
                if !v.whole || st.objects[v.id].place.is_none() {
                    self.gap=Some((x,"An ownership destination needs a live list or an empty slice slot. Do not overwrite a live owner."));
                    return None;
                }
                Value::Pointer(v.id)
            }
            "Literal" if n.op == "integer" => Value::Plain,
            "Paren" => self.expr(child("expr")?, st, d + 1)?,
            "OrPanic" => {
                // Only the built-in allocation status can be dropped here.
                // On failure the expression has no normal successor.
                let call = child("expr")?;
                if self.transfers
                    && s.node(call.node).kind == "Call"
                    && self
                        .r
                        .native_builtin(at(s.role(call.node, "callee")?), "append")
                {
                    return self.append_move(call, st, d + 1, true);
                }
                if s.node(call.node).kind != "Call"
                    || !(self
                        .r
                        .native_builtin(at(s.role(call.node, "callee")?), "make")
                        || self
                            .r
                            .library_member(at(s.role(call.node, "callee")?), "core:slice")
                            .as_deref()
                            == Some("clone"))
                {
                    return None;
                }
                self.expr(call, st, d + 1)?
            }
            "Unary" if matches!(n.op.as_str(), "!" | "-" | "+") => {
                let value = self.expr(child("expr")?, st, d + 1)?;
                if !value.scalar() {
                    return None;
                }
                if n.op == "!" {
                    value.negated()
                } else {
                    Value::Plain
                }
            }
            "Binary" if matches!(n.op.as_str(), "&&" | "||") => self.short_circuit(x, st, d)?,
            "Binary"
                if matches!(
                    n.op.as_str(),
                    "+" | "-" | "*" | "==" | "!=" | "<" | ">" | "<=" | ">="
                ) =>
            {
                let l = child("left")?;
                let r = child("right")?;
                let a = self.expr(l, st, d + 1)?;
                let b = self.expr(r, st, d + 1)?;
                if !a.scalar() || !b.scalar() {
                    return None;
                }
                if self.transfers {
                    transfer::comparison(s, x.node, a, b, l.node, r.node)
                } else {
                    Value::Plain
                }
            }
            "Selector" if self.transfers => self.selected(x, st, d)?,
            "Compound"
                if self.transfers
                    && child("type")
                        .is_some_and(|t| matches!(self.kind(t), Some(Kind::Record(_)))) =>
            {
                self.literal_record(x, self.type_definition(child("type")?)?, st, d + 1)?
            }
            "Compound"
                if self.mode != ContractMode::Vet
                    || self.transfers
                        && child("type").is_some_and(|t| s.role(t.node, "len").is_some()) =>
            {
                let v = self.local_array(child("type")?, st, d)?;
                for &e in s.group(x.node, "elems") {
                    self.plain(at(e), st, d + 1)?;
                }
                v
            }
            "Slice" => {
                let v = self.view(child("expr")?, st, d + 1)?;
                for k in ["low", "high"] {
                    if let Some(e) = child(k) {
                        self.plain(e, st, d + 1)?;
                    }
                }
                st.read(v)?;
                Value::Buffer(st.borrow(&[v], false)?)
            }
            "Index" => {
                let base = child("expr")?;
                let v = self.header(base, st, d + 1)?;
                self.plain(child("index")?, st, d + 1)?;
                if st.read(v).is_none() {
                    self.cause = st.prior_release(x, v);
                    self.gap=Some((x,"This read needs a live owner. A preceding release can invalidate the buffer and all views returned by helpers."));
                    return None;
                }
                if let Some(rows) = st.collection(v) {
                    // Row storage is independent of the outer header array.
                    // Tie all row aliases to the same drain obligation. A
                    // successful append may relocate headers, never the rows.
                    if rows != Rows::Full || st.objects[v.id].param.is_some() {
                        // The index has passed its own checks. The outstanding
                        // obligation belongs to the collection being indexed.
                        let reason = match rows {
                            Rows::Drained => "This collection was drained. Read its rows before the drain, while the row storage is still live.",
                            Rows::Empty => "This row access requires initialized rows. Initialize every row before indexing the collection.",
                            Rows::Full => "The ownership of individual rows through this parameter is unverified. Iterate over the rows directly.",
                        };
                        self.gap = Some((base, reason));
                        return None;
                    }
                    Value::Buffer(st.borrow(&[v], false)?)
                } else {
                    Value::Plain
                }
            }
            "Call" if !n.spans.contains_key("ellipsis") => {
                let callee = child("callee")?;
                let args = s.group(x.node, "args");
                if self.transfers && self.r.native_builtin(callee, "append") {
                    if let Some(id) = self.dynamic_target(x, st) {
                        self.grow(x, id, st, d + 1)?
                    } else {
                        self.append_move(x, st, d + 1, false)?
                    }
                } else if self.transfers
                    && ["reserve", "resize", "clear"]
                        .iter()
                        .any(|name| self.r.native_builtin(callee, name))
                {
                    let v = self.dynamic_target(x, st)?;
                    self.relocate(x, callee, v, st, d + 1)?
                } else if self.r.native_builtin(callee, "make") {
                    if self.transfers
                        && !args.is_empty()
                        && self.destination(at(args[0])) == Some(Destination::List)
                    {
                        if !(1..=3).contains(&args.len())
                            || args.len() > 1
                                && self.shapes.untyped_integer(at(args[1]), d + 1)? != 0
                        {
                            return None;
                        }
                        if args.len() == 3 {
                            let capacity = self.shapes.untyped_integer(at(args[2]), d + 1)?;
                            if !(0..=1_000_000).contains(&capacity) {
                                return None;
                            }
                        }
                        self.coverage.checked(x);
                        self.cover_allocation(x);
                        return Some(st.new_place(Destination::List));
                    }
                    if !args.is_empty() && self.dynamic_type(at(args[0])) {
                        if args.len() > 3 {
                            return None;
                        }
                        for &size in &args[1..] {
                            if !(0..=1_000_000)
                                .contains(&self.shapes.untyped_integer(at(size), d + 1)?)
                            {
                                return None;
                            }
                        }
                        let v = st.new_object(None);
                        st.objects[v.id].dynamic = true;
                        self.coverage.checked(x);
                        self.cover_allocation(x);
                        return Some(Value::Buffer(v));
                    }
                    let [ty, len] = args else { return None };
                    let storage = self.kind(at(*ty))?;
                    if self.mode != ContractMode::Vet
                        && s.node(*len).kind == "Call"
                        && self.r.native_builtin(at(s.role(*len, "callee")?), "len")
                    {
                        // Only ownership is under consideration here. This
                        // does not prove a size bound for the vet verdict.
                        self.plain(at(*len), st, d + 1)?;
                    } else {
                        let size = self.shapes.untyped_integer(at(*len), d + 1)?;
                        // Empty flat slices have no elements to alias. They still
                        // carry the same cleanup contract as nonempty slices.
                        let min = if storage == Kind::Buffer { 0 } else { 1 };
                        if !(min..=1_000_000).contains(&size) {
                            return None;
                        }
                    }
                    let v = st.new_object(None);
                    match storage {
                        Kind::Buffer => (),
                        Kind::Rows => st.objects[v.id].rows = Some(Rows::Empty),
                        _ => return None,
                    }
                    Value::Buffer(v)
                } else if self.r.native_builtin(callee, "len") {
                    let [arg] = args else { return None };
                    // Named slice results start with a zero header. Only
                    // len may observe it before ownership is established.
                    if !(self.result_root(st,at(*arg)) && matches!(self.binding(at(*arg),st),
                        Some(Value::Buffer(v)) if st.objects[v.id].vacant_slot())) {
                        self.header(at(*arg), st, d + 1)?;
                    }
                    Value::Plain
                } else if self.r.native_builtin(callee, "copy") {
                    let [dst, src] = args else {
                        return None;
                    };
                    let target = self.view(at(*dst), st, d + 1)?;
                    let source = self.view(at(*src), st, d + 1)?;
                    st.read(source)?;
                    st.touch(
                        target,
                        Effect {
                            write: true,
                            ..Effect::default()
                        },
                    )?;
                    if self.standalone(x) {
                        Value::Unit
                    } else {
                        Value::Plain
                    }
                } else if self.r.native_builtin(callee, "delete") {
                    let [arg] = args else { return None };
                    let v = self.header(at(*arg), st, d + 1)?;
                    if !self.standalone(x) {
                        return None;
                    }
                    if !st.permits_worker_access(v, true) {
                        self.gap = Some((
                            x,
                            "Wait for all workers borrowing this allocation before releasing it.",
                        ));
                        return None;
                    }
                    if st.release(v).is_none() {
                        self.cause = st.prior_release(x, v);
                        self.gap=Some((x,"This release needs a live whole owner. Check for a borrowed view, outstanding rows or an earlier release."));
                        return None;
                    }
                    st.objects[v.id].release_site = Some(x);
                    Value::Unit
                } else if let Some(name) = concurrent::member(self.r, callee) {
                    self.worker_call(x, &name, st, d + 1)?
                } else if let Some(name) = self.shared_member(callee) {
                    if self.mode == ContractMode::Worker {
                        self.gap=Some((x,"A worker cannot access the single-threaded shared pool. Use a synchronized cell."));
                        return None;
                    }
                    self.shared_call(x, &name, st, d + 1)?
                } else if let Some(op) = self.interface(callee) {
                    self.apply_interface(x, op, st, d + 1)?
                } else if self.transfers
                    && matches!(self.mode, ContractMode::Vet | ContractMode::Body)
                    && self.standalone(x)
                    && startup::output(self.r, callee) == Some(true)
                {
                    // Formatting a scalar cannot retain a slice. Prove its
                    // computation first. Do not assume an order for siblings
                    // with calls or other access effects, or a worker-safe
                    // formatter. Vet also verifies the imported SDK identity.
                    if args.len() > 1 && args.iter().any(|&id| {
                        !matches!(s.node(id).kind.as_str(), "Ident" | "Literal")
                    }) {
                        self.gap = Some((x, "Compute each output value in a separate statement before printing it so the order of accesses is explicit."));
                        return None;
                    }
                    for &arg in args {
                        if s.node(arg).kind == "Literal" && s.node(arg).op == "string" { continue; }
                        if !self.expr(at(arg), st, d + 1)?.scalar() {
                            self.gap = Some((at(arg), "This formatter needs a scalar argument in the ownership proof. Print an element or format the result outside the checked helper."));
                            return None;
                        }
                    }
                    Value::Unit
                } else if self.mode == ContractMode::Caller
                    && startup::output(self.r, callee).is_some()
                {
                    for &arg in args {
                        if s.node(arg).kind == "Literal" && s.node(arg).op == "string" {
                            continue;
                        }
                        match self.expr(at(arg), st, d + 1)? {
                            v if v.scalar() => (),
                            Value::Buffer(v) if st.collection(v).is_none() => st.read(v)?,
                            _ => return None,
                        }
                    }
                    Value::Unit
                } else if self.mode == ContractMode::Caller
                    && self.r.native_builtin(callee, "assert")
                {
                    let [arg] = args else {
                        return None;
                    };
                    self.plain(at(*arg), st, d + 1)?;
                    Value::Unit
                } else if self.r.native_builtin(callee, "panic") && self.standalone(x) {
                    // A literal carries no access or ownership effects. Keep
                    // checking the continuation without assuming divergence.
                    let [arg] = args else {
                        return None;
                    };
                    if s.node(*arg).kind != "Literal" || s.node(*arg).op != "string" {
                        return None;
                    }
                    Value::Unit
                } else {
                    let p = if let Some(Value::Callback(t)) =
                        self.r.symbol(callee).and_then(|id| st.names.get(&id))
                    {
                        if s.node(callee.node).kind != "Ident" {
                            return None;
                        }
                        *t
                    } else {
                        *self
                            .procedures
                            .get(&self.shapes.procedure(callee, d + 1)?)?
                    };
                    let summary = self.call_summary(p, x, d + 1)?;
                    let arity = summary.params.len() - summary.paths.len();
                    let actuals = if args.iter().any(|i| s.node(*i).kind == "FieldValue")
                        || summary
                            .params
                            .iter()
                            .any(|(_, k, _)| matches!(k, Kind::Callback(_)))
                    {
                        let mut slots = vec![None; arity];
                        for (i, &arg) in args.iter().enumerate() {
                            let (index, expr) = if s.node(arg).kind == "FieldValue" {
                                let name = s.text(s.role(arg, "field")?);
                                let slot = summary.params.iter().position(|(param, _, _)| {
                                    self.r.sources[param.file].text(param.node) == name
                                })?;
                                (slot, s.role(arg, "value")?)
                            } else {
                                (i, arg)
                            };
                            let value = if matches!(summary.params.get(index)?.1, Kind::Callback(_))
                            {
                                if let Some(Value::Callback(t)) =
                                    self.r.symbol(at(expr)).and_then(|id| st.names.get(&id))
                                {
                                    Value::Callback(*t)
                                } else {
                                    if !matches!(s.node(expr).kind.as_str(), "Ident" | "Selector") {
                                        return None;
                                    }
                                    let Some(target) = self
                                        .shapes
                                        .procedure(at(expr), d + 1)
                                        .and_then(|decl| self.procedures.get(&decl))
                                    else {
                                        self.gap=Some((at(expr),"Pass a known procedure or a binding with a checked callback type. A nil or unknown target has no verified effects."));
                                        return None;
                                    };
                                    Value::Callback(*target)
                                }
                            } else {
                                self.expr(at(expr), st, d + 1)?
                            };
                            if slots.get_mut(index)?.replace(value).is_some() {
                                return None;
                            }
                        }
                        slots.into_iter().collect::<Option<Vec<_>>>()?
                    } else {
                        args.iter()
                            .map(|&arg| self.expr(at(arg), st, d + 1))
                            .collect::<Option<Vec<_>>>()?
                    };
                    let v = self.apply(x, &summary, &actuals, st, d + 1)?;
                    // A flat fn product has one call site but separate objects.
                    // This evidence only survives if the full proof from main
                    // discharges every one of those obligations on every exit.
                    if self.mode == ContractMode::Vet
                        && self.r.sources[p.file].node(p.node).data["pure"] == true
                        && matches!(&summary.output, Output::Tuple(items) if items.contains(&Output::Owned))
                    {
                        self.cover_allocation(x);
                    }
                    if self.r.sources[p.file].node(p.node).kind == "ProcedureType" {
                        // Callback effects are conditional on every target being checked.
                        // These marks are only used after the whole proof closes.
                        self.coverage.pending_callbacks.remove(&x);
                        if matches!(
                            summary.output,
                            Output::From(..) | Output::Tuple(..) | Output::Record(..)
                        ) {
                            self.cover_allocation(x);
                        }
                    }
                    v
                }
            }
            _ => return None,
        };
        // These marks are published only if all local allocations are
        // consumed or transferred and the entire entry point closes.
        if matches!(n.kind.as_str(), "Call" | "OrPanic")
            && matches!(result,Value::Buffer(v) if v.whole && st.objects[v.id].param.is_none())
        {
            self.cover_allocation(x);
        }
        self.coverage.checked(x);
        Some(result)
    }

    // Execute each syntactic block once. Only normal fallthrough reaches
    // the next statement. All other edges unwind this scope before leaving.
    fn flow(&mut self, b: Ref, st: &mut State, d: usize, exits: &mut Vec<Exit>) -> Option<bool> {
        self.step(b, d)?;
        let s = &self.r.sources[b.file];
        if s.node(b.node).kind != "Block" || s.role(b.node, "label").is_some() {
            return None;
        }
        let mut deferred = vec![];
        let first_exit = exits.len();
        let first_object = st.objects.len();
        let mut normal = true;
        let mut locals = vec![];
        let at = |node| Ref { node, ..b };
        for &i in s.node(b.node).children.iter() {
            if comment_group(s, i) {
                continue;
            }
            if !normal {
                return None;
            }
            self.step(at(i), d + 1)?;
            let n = s.node(i);
            match n.kind.as_str() {
                "When" if self.mode != ContractMode::Vet => {
                    let selected = self.r.condition(at(s.role(i, "cond")?))?;
                    if let Some(arm) = s.role(i, if selected { "body" } else { "else" }) {
                        normal = self.flow(at(arm), st, d + 1, exits)?;
                    }
                }
                "For" | "Range" => normal = self.loop_flow(at(i), st, d + 1, exits)?,
                "If" => normal = self.if_flow(at(i), st, d + 1, exits)?,
                "Block" => normal = self.flow(at(i), st, d + 1, exits)?,
                "Other"
                    if matches!(n.op.as_str(), "break" | "continue")
                        && s.role(i, "label").is_none() =>
                {
                    let edge = if n.op == "break" {
                        Edge::Break
                    } else {
                        Edge::Continue
                    };
                    self.exit(at(i), st, edge, exits, d)?;
                    normal = false;
                }
                "Declaration"
                    if self.transfers
                        && s.group(i, "names").len() > 1
                        && s.group(i, "values")
                            .first()
                            .and_then(|&v| s.role(v, "callee"))
                            .is_some_and(|f| !self.r.native_builtin(at(f), "append")) =>
                {
                    let [call] = s.group(i, "values") else {
                        return None;
                    };
                    if !plain_local_attributes(s, i)
                        || !crate::scoped::names(s, i).is_empty()
                        || s.role(i, "type").is_some()
                    {
                        return None;
                    }
                    let names = s.group(i, "names");
                    let items = self.unpack_call(at(*call), names, st, d + 1)?;
                    for (&name, v) in names.iter().zip(items) {
                        if s.text(name) == "_" {
                            continue;
                        }
                        let key = self.r.symbol(at(name))?;
                        locals.push(key);
                        st.names.insert(key, v);
                    }
                }
                "Declaration" => {
                    let name = match s.group(i, "names") {
                        [name] => name,
                        [name, discard] if self.transfers && s.text(*discard) == "_" => {
                            // Only the append count witnesses insertion. Never
                            // infer success from the allocator error alone.
                            let [call] = s.group(i, "values") else {
                                return None;
                            };
                            if s.node(*call).kind != "Call"
                                || !self
                                    .r
                                    .native_builtin(at(s.role(*call, "callee")?), "append")
                            {
                                return None;
                            }
                            name
                        }
                        _ => return None,
                    };
                    if !plain_local_attributes(s, i) || s.node(*name).kind != "Ident" {
                        return None;
                    }
                    let ty = s.role(i, "type").map(at);
                    let val = match s.group(i, "values") {
                        [rhs] if !n.mutable && !n.immutable => {
                            self.shapes.procedure(at(*rhs), d + 1)?;
                            continue;
                        }
                        [rhs]
                            if matches!(ty.and_then(|t| self.kind(t)), Some(Kind::Callback(_))) =>
                        {
                            let Kind::Callback(t) = self.kind(ty?)? else {
                                return None;
                            };
                            self.bind_callback(t, at(*rhs), st, d + 1)?
                        }
                        [rhs] => {
                            let v = self.expr(at(*rhs), st, d + 1)?;
                            if let Some(t) = ty {
                                let k = match v {
                                    Value::Pack(idx) => Kind::Record(st.packs[idx].ty?),
                                    scalar if scalar.scalar() => Kind::Plain,
                                    Value::Buffer(v) if st.objects[v.id].rows.is_none() => {
                                        Kind::Buffer
                                    }
                                    Value::Buffer(_) => Kind::Rows,
                                    _ => return None,
                                };
                                let declared = self.kind(t)?;
                                if declared != k
                                    && !matches!((declared,k),(Kind::Record(a),Kind::Record(b)) if self.same_record(a,b))
                                {
                                    return None;
                                }
                            }
                            v
                        }
                        [] if n.mutable && (self.transfers || self.mode != ContractMode::Vet) => {
                            let ty = ty?;
                            if self.dynamic_type(ty) {
                                let v = st.new_object(None);
                                st.objects[v.id].dynamic = true;
                                Value::Buffer(v)
                            } else if let Some(dest) =
                                self.transfers.then(|| self.destination(ty)).flatten()
                            {
                                st.new_place(dest)
                            } else if self.mode == ContractMode::Vet && !self.transfers {
                                return None;
                            } else {
                                s.role(ty.node, "len")?;
                                self.local_array(ty, st, d + 1)?
                            }
                        }
                        _ => return None,
                    };
                    if matches!(val,Value::Pack(id) if st.packs[id].dynamic)
                        && !s
                            .group(i, "values")
                            .first()
                            .is_some_and(|&rhs| s.node(rhs).kind == "Compound")
                    {
                        self.gap=Some((at(i),"Do not copy a record containing a dynamic array. Borrow its slice instead."));
                        return None;
                    }
                    if let Value::Buffer(v) = val {
                        if (st.objects[v.id].dynamic && v.whole
                            || v.loan.is_none() && st.objects[v.id]
                                .place
                                .is_some_and(|p| p.kind != Destination::Slot))
                            && s.group(i, "values").first().is_some_and(|rhs| {
                                !matches!(s.node(*rhs).kind.as_str(), "Call" | "OrPanic")
                            })
                        {
                            self.gap = Some((
                                at(i),
                                "Do not copy an owning list header. Pass its address directly.",
                            ));
                            return None;
                        }
                    }
                    if !crate::scoped::names(s, i).is_empty() {
                        if !matches!(val, Value::Buffer(_)) {
                            return None;
                        }
                        deferred.push((
                            exits.len(),
                            at(*name),
                            at(*name),
                            Some(Effect {
                                consume: true,
                                ..Effect::default()
                            }),
                        ));
                    }
                    let key = self.r.symbol(at(*name))?;
                    locals.push(key);
                    st.names.insert(
                        key,
                        if val == Value::Plain {
                            Value::Flag(Guard::name(key))
                        } else {
                            val
                        },
                    );
                }
                "ExpressionStatement" => {
                    let call = at(s.role(i, "expr")?);
                    match self.expr(call, st, d + 1)? {
                        Value::Unit => (),
                        scalar if scalar.scalar() && self.mode == ContractMode::Caller => (),
                        Value::Buffer(v) if st.objects[v.id].obligation.is_some() => {
                            self.gap=Some((call,"A returned owner needs cleanup or transfer. Bind the result and clean it up or return it."));
                            return None;
                        }
                        _ => return None,
                    }
                }
                "Defer" => {
                    let stmt = s.role(i, "stmt")?;
                    if self.transfers && s.node(stmt).kind == "Block" {
                        // Only ordinary scalar observations. Validate the shape
                        // now, but resolve the view and its owner at each exit,
                        // in reverse order with releases and scoped bindings.
                        for &item in s.node(stmt).children.iter() {
                            if comment_group(s, item) { continue; }
                            self.step(at(item), d + 1)?;
                            let ([lhs], [rhs]) = (s.group(item, "lhs"), s.group(item, "rhs")) else {
                                return None;
                            };
                            if s.node(item).kind != "Assignment" || s.node(item).op != "="
                                || s.node(*lhs).kind != "Ident" || s.node(*rhs).kind != "Index"
                                || s.text(*lhs) != "_" && !st.names.get(&self.r.symbol(at(*lhs))?).copied()?.scalar()
                            {
                                return None;
                            }
                        }
                        deferred.push((exits.len(), at(stmt), at(stmt), None));
                        self.coverage.checked(at(i));
                        continue;
                    }
                    let call = s.role(stmt, "expr")?;
                    let callee = at(s.role(call, "callee")?);
                    let [arg] = s.group(call, "args") else {
                        return None;
                    };
                    if self.transfers && s.node(stmt).kind == "ExpressionStatement"
                        && s.node(call).kind == "Call" && startup::output(self.r,callee)==Some(true)
                        && matches!(self.mode,ContractMode::Vet | ContractMode::Body)
                        && (matches!(s.node(*arg).kind.as_str(),"Ident" | "Selector")
                            || s.node(*arg).kind=="Call"
                            && self.r.native_builtin(at(s.role(*arg,"callee")?), "len")
                            && matches!(s.group(*arg,"args"),[n] if matches!(s.node(*n).kind.as_str(),"Ident" | "Selector")))
                    {
                        deferred.push((exits.len(),at(call),at(*arg),None));
                        self.coverage.checked(at(i));
                        continue;
                    }
                    if s.node(stmt).kind != "ExpressionStatement"
                        || s.node(call).kind != "Call"
                        || !matches!(s.node(*arg).kind.as_str(), "Ident" | "Selector")
                        || s.node(call).spans.contains_key("ellipsis")
                    {
                        return None;
                    }
                    if self.result_root(st, at(*arg)) {
                        self.gap = Some((at(*arg), "Do not defer cleanup through a named result. Its final value belongs to the caller."));
                        return None;
                    }
                    let (v, ticket) = match self.binding(at(*arg), st)? {
                        Value::Buffer(v) => (v, false),
                        Value::Snapshot(v, _)
                            if self.shared_member(callee).as_deref() == Some("free_snapshot")
                                || concurrent::member(self.r, callee).as_deref()
                                    == Some("free_snapshot") =>
                        {
                            (v, true)
                        }
                        Value::Ticket(v, kind)
                            if v.whole
                                && concurrent::member(self.r, callee)
                                    .is_some_and(|name| concurrent::closes(kind, &name)) =>
                        {
                            (v, true)
                        }
                        Value::Ticket(v, _)
                            if self.shared_member(callee).as_deref() == Some("release") =>
                        {
                            (v, true)
                        }
                        _ => return None,
                    };
                    let effect = if ticket || self.r.native_builtin(callee, "delete") {
                        Effect {
                            consume: true,
                            ..Effect::default()
                        }
                    } else {
                        let p = *self
                            .procedures
                            .get(&self.shapes.procedure(callee, d + 1)?)?;
                        let summary = self.call_summary(p, at(call), d + 1)?;
                        let [(_, kind, effect)] = summary.params.as_slice() else {
                            return None;
                        };
                        if summary.output != Output::Unit
                            || *kind == Kind::Plain
                            || st.objects[v.id].rows != (*kind == Kind::Rows).then_some(Rows::Full)
                            || !effect.consume && !effect.drain
                        {
                            return None;
                        }
                        *effect
                    };
                    deferred.push((exits.len(), at(call), at(*arg), Some(effect)));
                }
                "Assignment" if self.transfers && s.group(i,"lhs").len()>1 => {
                    self.parallel_write(at(i),st,d+1)?;
                }
                "Assignment" => {
                    let ([lhs], [rhs]) = (s.group(i, "lhs"), s.group(i, "rhs")) else {
                        return None;
                    };
                    if n.op == "=" && s.node(*lhs).kind == "Ident" {
                        if let Some(Value::Callback(t)) = self
                            .r
                            .symbol(at(*lhs))
                            .and_then(|id| st.names.get(&id))
                            .copied()
                        {
                            self.bind_callback(t, at(*rhs), st, d + 1)?;
                            self.coverage.checked(at(i));
                            continue;
                        }
                    }
                    let value = self.expr(at(*rhs), st, d + 1)?;
                    if self.transfers && n.op == "=" && s.node(*lhs).kind == "Deref" {
                        let Value::Pointer(id) = self.expr(at(s.role(*lhs, "expr")?), st, d + 1)?
                        else {
                            return None;
                        };
                        if st.objects[id].place?.kind != Destination::Slot {
                            return None;
                        }
                        let Value::Buffer(v) = value else {
                            return None;
                        };
                        self.move_value(at(i), st, v, Some(id), None)?;
                    } else if n.op == "="
                        && st.named_result.is_some()
                        && s.node(*lhs).kind == "Ident"
                        && st.named_result == self.r.symbol(at(*lhs))
                    {
                        let key = st.named_result?;
                        if let Some(slot) = st.names.get_mut(&key) {
                            let Value::Buffer(v) = value else { return None };
                            if st.objects[v.id].dynamic || st.objects[v.id].rows.is_some() {
                                return None;
                            }
                            *slot = value;
                        } else if value.scalar() {
                            st.named_value = Some(value);
                        } else {
                            return None;
                        }
                    } else if self.transfers
                        && (n.op == "="
                            || value.scalar() && matches!(n.op.as_str(), "+=" | "-=" | "*="))
                        && s.node(*lhs).kind == "Selector"
                    {
                        self.set_field(at(*lhs), st, value, d + 1)?;
                    } else if s.node(*lhs).kind == "Ident" && s.text(*lhs) != "_" {
                        self.rebind(at(*lhs), &n.op, value, st)?;
                    } else if s.text(*lhs) != "_" {
                        if !value.scalar()
                            || s.node(*lhs).kind != "Index"
                            || !matches!(n.op.as_str(), "=" | "+=" | "-=" | "*=")
                        {
                            return None;
                        }
                        let v = self.view(at(s.role(*lhs, "expr")?), st, d + 1)?;
                        self.plain(at(s.role(*lhs, "index")?), st, d + 1)?;
                        if !st.permits_worker_access(v, true) {
                            self.gap=Some((at(*lhs),"Wait for all workers borrowing this allocation before writing through any alias."));
                            return None;
                        }
                        if st
                            .touch(
                                v,
                                Effect {
                                    write: true,
                                    read: n.op != "=",
                                    ..Effect::default()
                                },
                            )
                            .is_none()
                        {
                            self.gap=Some((at(*lhs),"This write needs live storage. A preceding release can invalidate every alias of the buffer."));
                            return None;
                        }
                        self.coverage.checked(at(*lhs));
                    }
                }
                "Return" => {
                    let result = match s.group(i, "values") {
                        [] if st.named_result.is_some() => st
                            .names
                            .get(&st.named_result?)
                            .copied()
                            .or(st.named_value)?,
                        [] => Value::Unit,
                        [v] => self.expr(at(*v), st, d + 1)?,
                        args if self.transfers => {
                            let mut items = vec![];
                            for &v in args {
                                items.push((String::new(), self.expr(at(v), st, d + 1)?));
                            }
                            st.pack(None, items)
                        }
                        _ => return None,
                    };
                    let result = self.publish_product(st,result)?;
                    self.exit(at(i), st, Edge::Return(result), exits, d)?;
                    normal = false;
                }
                _ => return None,
            }
            self.coverage.checked(at(i));
        }
        // A path that left the block before a defer was registered must
        // neither gain its cleanup nor be charged with a double release.
        // Fallthrough comes after all recorded exits.
        for (offset, path) in exits[first_exit..]
            .iter_mut()
            .map(|e| &mut e.state)
            .chain(normal.then_some(st))
            .enumerate()
        {
            let active = deferred.partition_point(|(start, ..)| *start <= first_exit + offset);
            for &(_, site, key, effect) in deferred[..active].iter().rev() {
                let Some(effect) = effect else {
                    if s.node(site.node).kind == "Block" {
                        let mut inner = Vec::new();
                        if !self.flow(site, path, d + 1, &mut inner)? || !inner.is_empty() {
                            return None;
                        }
                    } else if self.expr(site,path,d+1)? != Value::Unit {return None}
                    self.coverage.checked(site);
                    continue;
                };
                let (Value::Buffer(v) | Value::Ticket(v, _) | Value::Snapshot(v, _)) =
                    self.binding(key, path)?
                else {
                    return None;
                };
                self.step(site, d)?;
                if path.touch(v, effect).is_none() {
                    self.gap=Some((site,"A deferred or scoped release requires a live whole owner at scope exit. Check for a previous transfer, release or borrowed view."));
                    return None;
                }
                self.coverage.checked(site);
            }
            for key in &locals {
                path.names.remove(key);
            }
            // Stack-backed headers cannot outlive their lexical block.
            if path
                .jobs
                .iter()
                .any(|j| j.outlives_array(path, first_object))
            {
                return None;
            }
            for obj in &mut path.objects[first_object..] {
                if obj.local_array {
                    obj.effect.consume = true;
                }
            }
        }
        Some(normal)
    }
}

// A single representative row stands for every slot. Empty -> Full requires
// a distinct allocation for the exact induction index on each normal pass.
// Full -> Drained needs unconditional consumption. Neither loop can capture
// an outer reference, move a row between slots or escape early.
impl Proof<'_, '_, '_> {
    fn rows(&mut self, x: Ref, st: &mut State, d: usize) -> Option<()> {
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        let expr = s.role(x.node, "expr")?;
        let body = s.role(x.node, "body")?;
        let names = s.group(x.node, "names");
        if !s.node(x.node).op.is_empty()
            || ["label", "init", "value_type", "index_type"]
                .iter()
                .any(|k| s.role(x.node, k).is_some())
            || s.node(body).kind != "Block"
            || !names.iter().all(|n| s.node(*n).kind == "Ident")
        {
            return None;
        }
        let mut iteration = State::default();
        if s.node(expr).kind == "Binary" && s.node(expr).op == "..<" {
            let [index] = names else { return None };
            let lo = at(s.role(expr, "left")?);
            let hi = s.role(expr, "right")?;
            if self.shapes.untyped_integer(lo, d + 1)? != 0
                || s.node(hi).kind != "Call"
                || !self.r.native_builtin(at(s.role(hi, "callee")?), "len")
            {
                return None;
            }
            let [root] = s.group(hi, "args") else {
                return None;
            };
            let v = self.header(at(*root), st, d + 1)?;
            if st.objects[v.id].rows != Some(Rows::Empty) || st.objects[v.id].effect.consume {
                return None;
            }
            let mut statements = s
                .node(body)
                .children
                .iter()
                .copied()
                .filter(|i| !comment_group(s, *i));
            let set = statements.next()?;
            if statements.next().is_some()
                || s.node(set).kind != "Assignment"
                || s.node(set).op != "="
            {
                return None;
            }
            let ([lhs], [rhs]) = (s.group(set, "lhs"), s.group(set, "rhs")) else {
                return None;
            };
            let dst = at(s.role(*lhs, "expr")?);
            let sub = at(s.role(*lhs, "index")?);
            if s.node(*lhs).kind != "Index"
                || s.node(sub.node).kind != "Ident"
                || self.r.symbol(sub)? != self.r.symbol(at(*index))?
                || self.header(dst, st, d + 1)? != v
            {
                return None;
            }
            iteration
                .names
                .insert(self.r.symbol(at(*index))?, Value::Plain);
            let row = self.view(at(*rhs), &mut iteration, d + 1)?;
            if !row.whole
                || iteration.objects.len() != 1
                || iteration.objects[row.id].effect.consume
            {
                return None;
            }
            st.touch(
                v,
                Effect {
                    write: true,
                    ..Effect::default()
                },
            )?;
            st.objects[v.id].rows = Some(Rows::Full);
            self.coverage.checked(at(set));
        } else {
            let v = self.header(at(expr), st, d + 1)?;
            if st.collection(v) != Some(Rows::Full) || !(1..=2).contains(&names.len()) {
                return None;
            }
            let row = iteration.new_object(Some(0));
            iteration
                .names
                .insert(self.r.symbol(at(names[0]))?, Value::Buffer(row));
            if let Some(&idx) = names.get(1) {
                iteration
                    .names
                    .insert(self.r.symbol(at(idx))?, Value::Plain);
            }
            let mut exits = vec![];
            if !self.flow(at(body), &mut iteration, d + 1, &mut exits)? || !exits.is_empty() {
                return None;
            }
            if iteration.objects[row.id].released_when.is_some()
                || iteration.objects[1..].iter().any(|o| !o.effect.consume)
            {
                return None;
            }
            let e = iteration.objects[row.id].effect;
            st.touch(
                v,
                Effect {
                    read: true,
                    write: e.write,
                    drain: e.consume,
                    ..Effect::default()
                },
            )?;
        }
        Some(())
    }
}
