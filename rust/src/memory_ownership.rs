//! Compositional proof for ordinary procedures. Contracts refer to parameter
//! numbers, never a caller's storage ids. Only a completed body earns a
//! summary. An unsupported operation leaves the original verdict in charge.
use super::*;
use std::rc::Rc;
#[path = "memory_claim.rs"]
pub(crate) mod claim;
#[path = "memory_transfer_contract.rs"]
mod transfer;
use transfer::{Destination, Fill, Guard, Place};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    Unit,
    Plain,
    Buffer(View),
    Pointer(usize),
    Flag(Guard),
    Truth(bool),
    Count(Ref),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Output {
    Unit,
    Plain,
    From(usize, bool),
    Owned,
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
struct Effect {
    read: bool,
    write: bool,
    consume: bool,
    drain: bool,
    // At a call boundary: consumption on this boolean outcome only,
    // optionally into a destination formal or back to the caller.
    when: Option<bool>,
    owner: Option<usize>,
    forwarded: bool,
}

struct Summary {
    params: Vec<(Ref, Kind, Effect)>,
    output: Output,
}

#[derive(Clone)]
struct Object {
    param: Option<usize>,
    obligation: Option<Ref>,
    local_array: bool,
    rows: Option<Rows>,
    // A conditional release is never authority to access the object.
    // Only the opposite arm of the identical, unchanged scalar can use it.
    released_when: Option<Guard>,
    place: Option<Place>,
    effect: Effect,
}

#[derive(Default, Clone)]
struct State {
    names: HashMap<usize, Value>,
    named_result: Option<usize>,
    named_value: Option<Value>,
    objects: Vec<Object>,
}

impl State {
    fn new_object(&mut self, param: Option<usize>) -> View {
        let id = self.objects.len();
        self.objects.push(Object {
            param,
            obligation: None,
            local_array: false,
            rows: None,
            released_when: None,
            place: None,
            effect: Effect::default(),
        });
        View { id, whole: true }
    }

    fn touch(&mut self, v: View, effect: Effect) -> Option<()> {
        let object = self.objects.get_mut(v.id)?;
        if object.released_when.is_some() || object.effect.consume || effect.consume && !v.whole {
            return None;
        }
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
        object.effect.write |= effect.write;
        object.effect.consume |= effect.consume;
        Some(())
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
}

struct Proof<'b, 'a, 's> {
    r: &'a Resolver<'s>,
    procedures: &'a HashMap<Ref, Ref>,
    shapes: &'b mut values::Shapes<'a, 's>,
    summaries: HashMap<Ref, Option<Rc<Summary>>>,
    coverage: &'b mut Coverage,
    // A recursive view may fail while summarizing a dependency before
    // its own audit. Preserve the exact failed edge for the declaration.
    conflicts: HashMap<Ref, (NodeId, &'static str)>,
    gap: Option<(Ref, &'static str)>,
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
) -> bool {
    let mut proof = Proof {
        r,
        procedures,
        shapes,
        summaries: HashMap::new(),
        coverage,
        conflicts: HashMap::new(),
        gap: None,
        mode: ContractMode::Vet,
        // Use the same parameter-relative proof, still under vet's stricter
        // expression rules and startup checks. Re-prove every called body.
        transfers: claim::present(r.sources),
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
                && values::number(
                    self.r,
                    Ref {
                        node: s.role(elem.node, "elem")?,
                        ..t
                    },
                )
            {
                return Some(Kind::Rows);
            }
            if values::number(self.r, elem) {
                return Some(Kind::Buffer);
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
        let s = &self.r.sources[p.file];
        let at = |node| Ref { node, ..p };
        let sig = s.role(p.node, "type")?;
        let body = s.role(p.node, "body")?;
        if !s.thor
            || s.node(p.node).data["pure"] == true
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
                    Kind::Plain => Value::Plain,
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
        let mut boolean = false;
        let mut named = None;
        let out = if let Some(fields) = s.role(sig, "results") {
            let [field] = s.node(fields).children.as_ref() else {
                return None;
            };
            let ty = at(s.role(*field, "type")?);
            boolean = self.transfers && self.r.native_builtin(ty, "bool");
            if s.role(*field, "default").is_some() || !s.group(*field, "attributes").is_empty() {
                return None;
            }
            match s.group(*field, "names") {
                [] => (),
                [n] if s.text(*n) == "_" => (),
                [n] if boolean => {
                    named = Some(self.r.symbol(at(*n))?);
                }
                _ => return None,
            }
            Some(self.kind(ty)?)
        } else {
            None
        };
        state.named_result = named;
        let returned = if out == Some(Kind::Buffer)
            && s.node(body)
                .children
                .iter()
                .find(|n| !comment_group(s, **n))
                .is_some_and(|n| {
                    s.node(*n).kind == "If"
                        && s.role(*n, "body").is_some_and(|b| {
                            s.node(b)
                                .children
                                .iter()
                                .any(|i| s.node(*i).kind == "Return")
                        })
                })
            && claim::marked(s, s.node(p.node).parent?)
        {
            self.inductive_view(p, at(body), &params, &mut state, d + 1)?
        } else {
            self.block(at(body), &mut state, d + 1, true)?
        };
        let mut transferred = None;
        let output = match (returned, out) {
            (v, Some(Kind::Plain)) if v.scalar() => Output::Plain,
            (Value::Unit, None) => Output::Unit,
            (Value::Buffer(v), Some(Kind::Buffer)) => {
                if state.touch(v, Effect::default()).is_none() {
                    self.gap = Some((
                        at(body),
                        "The returned view refers to storage released before this procedure exits.",
                    ));
                    return None;
                }
                if state.objects[v.id].rows.is_some() {
                    return None;
                }
                match state.objects[v.id].param {
                    Some(i) if self.transfers && v.whole && claim::takes_result(s, p.node, i) => {
                        state.objects[v.id].effect.consume = true;
                        state.objects[v.id].effect.forwarded = true;
                        Output::Owned
                    }
                    Some(i) => Output::From(
                        i,
                        v.whole
                            && !s
                                .node(p.node)
                                .parent
                                .is_some_and(|decl| claim::marked(s, decl)),
                    ),
                    None if v.whole => {
                        transferred = Some(v.id);
                        Output::Owned
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        for (id, object) in state.objects.iter().enumerate() {
            if let Some(i) = object.param {
                let mut effect = object.effect;
                if let Some(g) = object.released_when {
                    let Value::Flag(result) = returned else {
                        self.gap=Some((at(body),"The ownership transfer depends on a condition that is not proved by the returned flag."));
                        return None;
                    };
                    if !boolean || result.key != g.key {
                        self.gap=Some((at(body),"The returned flag must identify exactly when ownership was transferred."));
                        return None;
                    }
                    effect.consume = true;
                    effect.when = Some(g.positive == result.positive);
                }
                params[i].2 = effect
            } else if object.released_when.is_some() {
                self.gap=Some((object.obligation.unwrap_or(at(body)),"Ownership is conditional here. Test the returned flag and release or transfer the input on the path that keeps it."));
                return None;
            } else if object.vacant_slot() {
                continue;
            } else if !object.effect.consume && !object.local_array && Some(id) != transferred {
                if let Some(origin) = object.obligation {
                    self.gap = Some((
                        origin,
                        if object.place.is_some() {
                            "A transfer destination still owns storage. Release the populated slot or drain the rows and release the dynamic list."
                        } else {
                            "A returned owner needs cleanup or transfer. Use a scoped binding, delete it, or return the owner."
                        },
                    ));
                } else if self.mode == ContractMode::Caller {
                    continue;
                }
                return None;
            }
        }
        self.coverage.checked(p);
        let summary = Rc::new(Summary { params, output });
        self.summaries.insert(p, Some(summary.clone()));
        Some(summary)
    }

    fn apply(
        &mut self,
        at: Ref,
        p: Ref,
        actuals: &[Value],
        st: &mut State,
        d: usize,
    ) -> Option<Value> {
        let summary = self.summary(p, d)?;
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
                (Kind::Buffer | Kind::Rows, Value::Buffer(v)) => {
                    let rows = st.objects.get(v.id)?.rows;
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
                    if seen
                        .insert(v.id, exclusive)
                        .is_some_and(|old| old || exclusive)
                    {
                        self.gap = Some((at, "A released argument may alias another argument. Pass distinct owners or keep cleanup in the caller."));
                        return None;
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
                        self.gap = Some((at, "The helper needs live storage, and a release needs the whole owner. Check earlier cleanup and the source of this view."));
                        return None;
                    }
                }
                _ => return None,
            }
        }
        Some(match summary.output {
            Output::Unit => Value::Unit,
            Output::Plain if conditional => Value::Flag(Guard::site(at, true)),
            Output::Plain => Value::Plain,
            Output::Owned => {
                let v = st.new_object(None);
                st.objects[v.id].obligation = Some(at);
                Value::Buffer(v)
            }
            Output::From(i, whole) => {
                let Value::Buffer(v) = actuals[i] else {
                    return None;
                };
                Value::Buffer(View {
                    id: v.id,
                    whole: whole && v.whole,
                })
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
        st.objects.get(v.id)?.rows.is_none().then_some(v)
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
                        self.gap = Some((x, "This use requires a live owner. Check the transfer result before using an input or alias after a possible release or transfer."));
                        return None;
                    }
                    if self.transfers && obj.effect.consume {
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
                }
                if self.transfers && v == Value::Plain {
                    Value::Flag(Guard::name(key))
                } else {
                    v
                }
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
                    || !self
                        .r
                        .native_builtin(at(s.role(call.node, "callee")?), "make")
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
            "Compound" if self.mode != ContractMode::Vet => {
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
                Value::Buffer(View { whole: false, ..v })
            }
            "Index" => {
                let v = self.view(child("expr")?, st, d + 1)?;
                self.plain(child("index")?, st, d + 1)?;
                if st.read(v).is_none() {
                    self.gap=Some((x,"This read needs a live owner. A preceding release can invalidate the buffer and all views returned by helpers."));
                    return None;
                }
                Value::Plain
            }
            "Call" if !n.spans.contains_key("ellipsis") => {
                let callee = child("callee")?;
                let args = s.group(x.node, "args");
                if self.transfers && self.r.native_builtin(callee, "append") {
                    self.append_move(x, st, d + 1, false)?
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
                        return Some(st.new_place(Destination::List));
                    }
                    let [ty, len] = args else { return None };
                    if self.mode != ContractMode::Vet
                        && s.node(*len).kind == "Call"
                        && self.r.native_builtin(at(s.role(*len, "callee")?), "len")
                    {
                        // Only ownership is under consideration here. This
                        // does not prove a size bound for the vet verdict.
                        self.plain(at(*len), st, d + 1)?;
                    } else {
                        let size = self.shapes.untyped_integer(at(*len), d + 1)?;
                        if !(1..=1_000_000).contains(&size) {
                            return None;
                        }
                    }
                    let v = st.new_object(None);
                    match self.kind(at(*ty))? {
                        Kind::Buffer => (),
                        Kind::Rows => st.objects[v.id].rows = Some(Rows::Empty),
                        _ => return None,
                    }
                    Value::Buffer(v)
                } else if self.r.native_builtin(callee, "len") {
                    let [arg] = args else { return None };
                    self.header(at(*arg), st, d + 1)?;
                    Value::Plain
                } else if self.mode != ContractMode::Vet && self.r.native_builtin(callee, "copy") {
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
                    if st.release(v).is_none() {
                        self.gap=Some((x,"This release needs a live whole owner. Check for a borrowed view, outstanding rows or an earlier release."));
                        return None;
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
                            Value::Buffer(v) if st.objects[v.id].rows.is_none() => st.read(v)?,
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
                } else if self.mode == ContractMode::Caller
                    && self.r.native_builtin(callee, "panic")
                {
                    let [arg] = args else {
                        return None;
                    };
                    if s.node(*arg).kind != "Literal" || s.node(*arg).op != "string" {
                        return None;
                    }
                    Value::Unit
                } else {
                    let p = *self
                        .procedures
                        .get(&self.shapes.procedure(callee, d + 1)?)?;
                    let actuals = if args.iter().any(|i| s.node(*i).kind == "FieldValue") {
                        let summary = self.summary(p, d + 1)?;
                        let mut slots = vec![None; summary.params.len()];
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
                            let value = self.expr(at(expr), st, d + 1)?;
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
                    self.apply(x, p, &actuals, st, d + 1)?
                }
            }
            _ => return None,
        };
        // These marks are published only if all local allocations are
        // consumed or transferred and the entire entry point closes.
        if matches!(n.kind.as_str(), "Call" | "OrPanic")
            && matches!(result,Value::Buffer(v) if v.whole && st.objects[v.id].param.is_none())
        {
            if let Some(mark) = self.coverage.reclaimed.get_mut(&x) {
                *mark = Some(true);
            }
        }
        self.coverage.checked(x);
        Some(result)
    }

    // A defer always belongs to this lexical block. A terminal conditional
    // projects both return paths onto the same result before outer cleanup.
    fn block(&mut self, b: Ref, st: &mut State, d: usize, outer: bool) -> Option<Value> {
        self.step(b, d)?;
        let s = &self.r.sources[b.file];
        if s.node(b.node).kind != "Block" || s.role(b.node, "label").is_some() {
            return None;
        }
        self.statements(b, &s.node(b.node).children, st, d, outer)
    }
    fn statements(
        &mut self,
        b: Ref,
        list: &[NodeId],
        st: &mut State,
        d: usize,
        outer: bool,
    ) -> Option<Value> {
        let s = &self.r.sources[b.file];
        let at = |node| Ref { node, ..b };
        let mut deferred = vec![];
        let mut result = Value::Unit;
        let mut returned = false;
        for (index, &i) in list.iter().enumerate() {
            if comment_group(s, i) {
                continue;
            }
            if returned {
                return None;
            }
            self.step(at(i), d + 1)?;
            let n = s.node(i);
            match n.kind.as_str() {
                "When" if self.mode != ContractMode::Vet => {
                    let selected = self.r.condition(at(s.role(i, "cond")?))?;
                    if let Some(arm) = s.role(i, if selected { "body" } else { "else" }) {
                        self.block(at(arm), st, d + 1, false)?;
                    }
                }
                "Range" => self.rows(at(i), st, d + 1)?,
                "If" if self.transfers && outer && self.terminal_arm(at(i)) => {
                    result = self.transfer_exits(at(i), &list[index + 1..], st, d + 1)?;
                    self.coverage.checked(at(i));
                    break;
                }
                "If" => self.branch(at(i), st, d + 1)?,
                "Block" => {
                    self.block(at(i), st, d + 1, false)?;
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
                        [rhs] => {
                            let v = self.expr(at(*rhs), st, d + 1)?;
                            if let Some(t) = ty {
                                let k = match v {
                                    scalar if scalar.scalar() => Kind::Plain,
                                    Value::Buffer(v) if st.objects[v.id].rows.is_none() => {
                                        Kind::Buffer
                                    }
                                    Value::Buffer(_) => Kind::Rows,
                                    _ => return None,
                                };
                                if self.kind(t)? != k {
                                    return None;
                                }
                            }
                            v
                        }
                        [] if n.mutable && (self.transfers || self.mode != ContractMode::Vet) => {
                            let ty = ty?;
                            if let Some(dest) =
                                self.transfers.then(|| self.destination(ty)).flatten()
                            {
                                st.new_place(dest)
                            } else if self.mode == ContractMode::Vet {
                                return None;
                            } else {
                                s.role(ty.node, "len")?;
                                self.local_array(ty, st, d + 1)?
                            }
                        }
                        _ => return None,
                    };
                    if let Value::Buffer(v) = val {
                        if st.objects[v.id]
                            .place
                            .is_some_and(|p| p.kind != Destination::Slot)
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
                        let Value::Buffer(v) = val else { return None };
                        deferred.push((
                            at(*name),
                            v,
                            Effect {
                                consume: true,
                                ..Effect::default()
                            },
                        ));
                    }
                    st.names.insert(self.r.symbol(at(*name))?, val);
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
                    let call = s.role(stmt, "expr")?;
                    let callee = at(s.role(call, "callee")?);
                    let [arg] = s.group(call, "args") else {
                        return None;
                    };
                    if s.node(stmt).kind != "ExpressionStatement"
                        || s.node(call).kind != "Call"
                        || s.node(*arg).kind != "Ident"
                        || s.node(call).spans.contains_key("ellipsis")
                    {
                        return None;
                    }
                    let v = self.header(at(*arg), st, d + 1)?;
                    let effect = if self.r.native_builtin(callee, "delete") {
                        Effect {
                            consume: true,
                            ..Effect::default()
                        }
                    } else {
                        let p = *self
                            .procedures
                            .get(&self.shapes.procedure(callee, d + 1)?)?;
                        let summary = self.summary(p, d + 1)?;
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
                    deferred.push((at(call), v, effect));
                }
                "Assignment" => {
                    let ([lhs], [rhs]) = (s.group(i, "lhs"), s.group(i, "rhs")) else {
                        return None;
                    };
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
                        && outer
                        && st.named_result.is_some()
                        && s.node(*lhs).kind == "Ident"
                        && st.named_result == self.r.symbol(at(*lhs))
                        && value.scalar()
                    {
                        st.named_value = Some(value);
                    } else if s.text(*lhs) != "_" {
                        if !value.scalar()
                            || s.node(*lhs).kind != "Index"
                            || !matches!(n.op.as_str(), "=" | "+=" | "-=" | "*=")
                        {
                            return None;
                        }
                        let v = self.view(at(s.role(*lhs, "expr")?), st, d + 1)?;
                        self.plain(at(s.role(*lhs, "index")?), st, d + 1)?;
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
                    }
                }
                "Return" if outer => {
                    result = match s.group(i, "values") {
                        [] if st.named_result.is_some() => st.named_value?,
                        [] => Value::Unit,
                        [v] => self.expr(at(*v), st, d + 1)?,
                        _ => return None,
                    };
                    returned = true;
                }
                _ => return None,
            }
            self.coverage.checked(at(i));
        }
        for (site, v, effect) in deferred.into_iter().rev() {
            if st.touch(v, effect).is_none() {
                self.gap=Some((site,"A deferred or scoped release requires a live whole owner at scope exit. Check for a previous transfer, release or borrowed view."));
                return None;
            }
        }
        Some(result)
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
            if self.mode != ContractMode::Vet
                && st.objects[v.id].rows.is_none()
                && (1..=2).contains(&names.len())
            {
                // One scalar iteration may accumulate plain values only. Its
                // body cannot reach an owner or mutate a conditional guard.
                st.read(v)?;
                for &name in names {
                    if s.text(name) != "_" {
                        iteration
                            .names
                            .insert(self.r.symbol(at(name))?, Value::Plain);
                    }
                }
                for &i in s
                    .node(body)
                    .children
                    .iter()
                    .filter(|i| !comment_group(s, **i))
                {
                    self.step(at(i), d + 1)?;
                    let ([lhs], [rhs]) = (s.group(i, "lhs"), s.group(i, "rhs")) else {
                        return None;
                    };
                    if s.node(i).kind != "Assignment"
                        || !matches!(s.node(i).op.as_str(), "+=" | "-=" | "*=")
                        || s.node(*lhs).kind != "Ident"
                        || st.names.get(&self.r.symbol(at(*lhs))?) != Some(&Value::Plain)
                    {
                        return None;
                    }
                    self.plain(at(*rhs), &mut iteration, d + 1)?;
                    if !iteration.objects.is_empty() {
                        return None;
                    }
                }
                return Some(());
            }
            if st.objects[v.id].rows != Some(Rows::Full) || !(1..=2).contains(&names.len()) {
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
            self.block(at(body), &mut iteration, d + 1, false)?;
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

// No cartesian product of paths. Each object can carry one unresolved
// condition. Two unrelated guards may coexist on independent owners.
impl Proof<'_, '_, '_> {
    fn branch(&mut self, x: Ref, st: &mut State, d: usize) -> Option<()> {
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        if s.role(x.node, "init").is_some() || s.role(x.node, "label").is_some() {
            return None;
        }
        let (guard, mut yes, mut no) = self.fork(x, st, d)?;
        self.block(at(s.role(x.node, "body")?), &mut yes, d + 1, false)?;
        if let Some(other) = s.role(x.node, "else") {
            self.block(at(other), &mut no, d + 1, false)?;
        }
        self.join(x, st, yes, no, guard, None)
    }
}
