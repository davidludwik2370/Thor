//! Contract transfers use the allocation id, never the spelling of the
//! argument. Only a proven outcome can reactivate a conditional owner.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Destination {
    Slot,
    List,
    Fixed,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Key {
    Name(usize),
    Site(Ref),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Guard {
    pub key: Key,
    pub positive: bool,
}
impl Guard {
    pub(super) fn name(id: usize) -> Self {
        Self {
            key: Key::Name(id),
            positive: true,
        }
    }
    pub(super) fn site(x: Ref, positive: bool) -> Self {
        Self {
            key: Key::Site(x),
            positive,
        }
    }
    fn opposite(self) -> Self {
        Self {
            positive: !self.positive,
            ..self
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Fill {
    Empty,
    On(Guard),
    Full,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Place {
    pub kind: Destination,
    pub fill: Fill,
}
impl Place {
    pub(super) fn empty(kind: Destination) -> Self {
        Self {
            kind,
            fill: Fill::Empty,
        }
    }
}
impl Object {
    pub(super) fn vacant_slot(&self) -> bool {
        self.place.is_some_and(|p| {
            p.fill == Fill::Empty && p.kind == Destination::Slot
                || p.kind == Destination::Fixed
                    && (self.rows == Some(Rows::Drained) || p.fill == Fill::Empty)
        })
    }
    // All aliases see the same predicate. An unrelated condition cannot
    // discharge this release, even if the two flags have the same type.
    fn refine(&mut self, g: Guard) {
        if let Some(test) = self.released_when {
            if test.key == g.key {
                self.released_when = None;
                self.effect.consume = test == g;
                if !self.effect.consume {
                    self.effect.owner = None;
                }
            }
        }
        if let Some(p) = &mut self.place {
            if let Fill::On(test) = p.fill {
                if test.key == g.key {
                    p.fill = if test == g { Fill::Full } else { Fill::Empty };
                }
            }
        }
    }
}
impl State {
    pub(super) fn new_place(&mut self, kind: Destination) -> Value {
        let v = self.new_object(None);
        self.objects[v.id].place = Some(Place::empty(kind));
        if kind != Destination::Slot {
            self.objects[v.id].rows = Some(Rows::Full);
        }
        Value::Buffer(v)
    }
}
impl Value {
    pub(super) fn scalar(self) -> bool {
        matches!(
            self,
            Value::Plain | Value::Flag(_) | Value::Truth(_) | Value::Count(_)
        )
    }
    pub(super) fn negated(self) -> Self {
        match self {
            Self::Flag(g) => Self::Flag(g.opposite()),
            Self::Truth(b) => Self::Truth(!b),
            _ => Self::Plain,
        }
    }
}

// A one-element append reports 0 or 1. The optional error by itself is
// insufficient evidence of insertion. Preserve the count's identity until
// a comparison establishes which outcome the boolean represents.
pub(super) fn comparison(
    s: &crate::ast::Source,
    node: NodeId,
    a: Value,
    b: Value,
    l: NodeId,
    r: NodeId,
) -> Value {
    let op = s.node(node).op.as_str();
    if matches!(op, "==" | "!=") {
        if let (Value::Flag(g), Value::Truth(t)) | (Value::Truth(t), Value::Flag(g)) = (a, b) {
            return Value::Flag(if t == (op == "==") { g } else { g.opposite() });
        }
    }
    let (site, other, op) = match (a, b) {
        (Value::Count(site), _) => (site, r, op),
        (_, Value::Count(site)) => (
            site,
            l,
            match op {
                "<" => ">",
                "<=" => ">=",
                ">" => "<",
                ">=" => "<=",
                other => other,
            },
        ),
        _ => return Value::Plain,
    };
    if s.node(other).kind != "Literal" {
        return Value::Plain;
    }
    match (op, s.text(other)) {
        ("==" | ">=", "1") | ("!=" | ">", "0") => Value::Flag(Guard::site(site, true)),
        ("!=" | "<", "1") | ("==" | "<=", "0") => Value::Flag(Guard::site(site, false)),
        _ => Value::Plain,
    }
}

impl Proof<'_, '_, '_> {
    pub(super) fn destination(&self, ty: Ref) -> Option<Destination> {
        let s = &self.r.sources[ty.file];
        let t = s.node(ty.node);
        if !t.op.is_empty() {
            return None;
        }
        if t.kind == "ArrayType" && self.kind(ty) == Some(Kind::Buffer) {
            return Some(Destination::Slot);
        }
        if t.kind != "DynamicArrayType" {
            return None;
        }
        let elem = s.role(ty.node, "elem")?;
        if s.node(elem).kind != "ArrayType"
            || self.kind(Ref { node: elem, ..ty }) != Some(Kind::Buffer)
        {
            return None;
        }
        Some(if s.role(ty.node, "capacity").is_some() {
            Destination::Fixed
        } else {
            Destination::List
        })
    }
    // Exclude siblings with unspecified order and elidable/short-circuit
    // expressions. These shapes evaluate the transfer exactly once.
    pub(super) fn transfer_context(&self, x: Ref) -> bool {
        let s = &self.r.sources[x.file];
        let mut child = x.node;
        while let Some(p) = s.node(child).parent {
            let n = s.node(p);
            match n.kind.as_str() {
                "Paren" | "OrPanic" => (),
                "Unary" if n.op == "!" => (),
                "Binary"
                    if matches!(n.op.as_str(), "==" | "!=" | ">" | "<" | ">=" | "<=")
                        && n.children.iter().all(|v| {
                            *v == child
                                || s.node(*v).kind == "Literal"
                                || self.r.native_builtin(Ref { node: *v, ..x }, "true")
                                || self.r.native_builtin(Ref { node: *v, ..x }, "false")
                        }) =>
                {
                    ()
                }
                "Declaration" | "Return" => return s.group(p, "values") == [child],
                "Assignment" => {
                    return s.group(p, "rhs") == [child]
                        && s.group(p, "lhs").iter().all(|n| s.node(*n).kind == "Ident")
                }
                "ExpressionStatement" => return true,
                "If" => return s.role(p, "cond") == Some(child),
                _ => return false,
            }
            child = p;
        }
        false
    }
    pub(super) fn move_value(
        &mut self,
        at: Ref,
        st: &mut State,
        v: View,
        dest: Option<usize>,
        guard: Option<Guard>,
    ) -> Option<()> {
        let obj = st.objects.get(v.id)?;
        if !v.whole
            || obj.rows.is_some()
            || obj.effect.consume
            || obj.released_when.is_some()
            || obj.local_array
            || dest == Some(v.id)
        {
            self.gap=Some((at,"A transfer requires a live whole owner, distinct from its destination. Check earlier transfers, cleanup and borrowed views."));
            return None;
        }
        let mut owner = None;
        let mut forwarded = false;
        if let Some(id) = dest {
            let local_source = obj.param.is_none();
            let parent = st.objects.get_mut(id)?;
            // .owns describes exactly which parameter reached the caller.
            // A hidden insertion could populate the destination even on failure.
            if parent.param.is_some() && local_source {
                self.gap = Some((
                    at,
                    "A caller-owned destination can only receive the whole input named by .owns.",
                ));
                return None;
            }
            let p = parent.place.as_mut()?;
            if parent.effect.consume
                || parent.released_when.is_some()
                || parent.rows == Some(Rows::Drained)
                || p.kind == Destination::Slot && p.fill != Fill::Empty
            {
                self.gap=Some((at,"The destination must be live. A slice slot must be empty before receiving an owner."));
                return None;
            }
            p.fill = match (p.fill, guard) {
                (Fill::Empty, Some(g)) => Fill::On(g),
                _ => Fill::Full,
            };
            parent.effect.write = true;
            owner = parent.param;
            // A local slot can subsequently become the procedure result.
            // Losing the old alias alone is not evidence of .consume.
            forwarded = owner.is_none() && p.kind == Destination::Slot;
            if owner.is_none() {
                parent.obligation = Some(at);
            }
        }
        let obj = &mut st.objects[v.id];
        obj.effect.owner = owner;
        obj.effect.forwarded |= forwarded;
        obj.effect.consume = guard.is_none();
        obj.released_when = guard;
        if obj.param.is_none() {
            obj.obligation = Some(at);
        }
        Some(())
    }
    pub(super) fn append_move(
        &mut self,
        x: Ref,
        st: &mut State,
        d: usize,
        panic_on_error: bool,
    ) -> Option<Value> {
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        if !self.transfer_context(x) || s.node(x.node).spans.contains_key("ellipsis") {
            return None;
        }
        let [list, row] = s.group(x.node, "args") else {
            return None;
        };
        let Value::Pointer(id) = self.expr(at(*list), st, d + 1)? else {
            return None;
        };
        let target = st.objects[id].place?.kind;
        if target == Destination::Slot || panic_on_error && target == Destination::Fixed {
            return None;
        }
        let v = self.view(at(*row), st, d + 1)?;
        let guard = (!panic_on_error).then(|| Guard::site(x, true));
        self.move_value(x, st, v, Some(id), guard)?;
        if panic_on_error {
            Some(Value::Plain)
        } else {
            Some(Value::Count(x))
        }
    }
    pub(super) fn fork(
        &mut self,
        x: Ref,
        st: &mut State,
        d: usize,
    ) -> Option<(Option<Guard>, State, State)> {
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        if s.role(x.node, "init").is_some() || s.role(x.node, "label").is_some() {
            return None;
        }
        let cond = s.role(x.node, "cond")?;
        let val = self.expr(at(cond), st, d + 1)?;
        if !val.scalar() {
            return None;
        }
        let (name, positive) = if s.node(cond).kind == "Unary" && s.node(cond).op == "!" {
            (s.role(cond, "expr")?, false)
        } else {
            (cond, true)
        };
        let guard = if let Value::Flag(g) = val {
            Some(g)
        } else if s.node(name).kind == "Ident" {
            self.r
                .symbol(at(name))
                .filter(|id| st.names.get(id) == Some(&Value::Plain))
                .map(|id| Guard {
                    positive,
                    ..Guard::name(id)
                })
        } else {
            None
        };
        for _ in 0..st.names.len() + st.objects.len() {
            self.step(x, d)?;
        }
        let mut yes = st.clone();
        let mut no = st.clone();
        if let Some(g) = guard {
            for (a, b) in yes.objects.iter_mut().zip(&mut no.objects) {
                a.refine(g);
                b.refine(g.opposite());
            }
        }
        Some((guard, yes, no))
    }

    pub(super) fn terminal_arm(&self, x: Ref) -> bool {
        let s = &self.r.sources[x.file];
        s.role(x.node, "body").is_some_and(|b| {
            s.node(b)
                .children
                .iter()
                .rev()
                .find(|i| !comment_group(s, **i))
                .is_some_and(|i| s.node(*i).kind == "Return")
        })
    }

    pub(super) fn transfer_exits(
        &mut self,
        x: Ref,
        tail: &[NodeId],
        st: &mut State,
        d: usize,
    ) -> Option<Value> {
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        let (guard, mut yes, mut no) = self.fork(x, st, d)?;
        let a = self.block(at(s.role(x.node, "body")?), &mut yes, d + 1, true)?;
        let b = if let Some(other) = s.role(x.node, "else") {
            if tail.iter().any(|i| !comment_group(s, *i)) {
                return None;
            }
            self.block(at(other), &mut no, d + 1, true)?
        } else {
            self.statements(x, tail, &mut no, d + 1, true)?
        };
        if a == Value::Unit && b == Value::Unit {
            self.join(x, st, yes, no, guard, None)?;
            return Some(Value::Unit);
        }
        if !a.scalar() || !b.scalar() {
            return None;
        }
        self.join(x, st, yes, no, guard, Some((a, b)))?;
        Some(Value::Flag(Guard::site(x, true)))
    }

    pub(super) fn join(
        &mut self,
        x: Ref,
        st: &mut State,
        yes: State,
        no: State,
        guard: Option<Guard>,
        returns: Option<(Value, Value)>,
    ) -> Option<()> {
        let n = st.objects.len();
        if yes.objects[n..].iter().chain(&no.objects[n..]).any(|o| {
            (!o.effect.consume && !o.local_array && !o.vacant_slot()) || o.released_when.is_some()
        }) {
            self.gap=Some((x,"An allocation remains outstanding in a branch. Check cleanup and ownership transfer on both paths."));
            return None;
        }
        for ((dst, mut a), mut b) in st.objects.iter_mut().zip(yes.objects).zip(no.objects) {
            // Draining an empty local list has no effect. A formal list can
            // already contain rows on entry, so never use this rule for it.
            if a.rows != b.rows {
                for o in [&mut a, &mut b] {
                    if o.param.is_none()
                        && o.rows == Some(Rows::Full)
                        && o.place.is_some_and(|p| p.fill == Fill::Empty)
                    {
                        o.rows = Some(Rows::Drained);
                        o.effect.drain = true;
                    }
                }
            }
            if a.rows != b.rows || a.effect.drain != b.effect.drain {
                return None;
            }
            dst.rows = a.rows;
            dst.obligation = a.obligation.or(b.obligation);
            dst.effect.drain = a.effect.drain;
            dst.effect.read = a.effect.read || b.effect.read;
            dst.effect.write = a.effect.write || b.effect.write;
            if let (Some(pa), Some(pb)) = (a.place, b.place) {
                let kind = pa.kind;
                if kind == Destination::Slot {
                    // A slot cleaned on its only populated arm is retired.
                    if pa.fill == Fill::Empty && b.effect.consume {
                        a.effect.consume = true;
                    }
                    if pb.fill == Fill::Empty && a.effect.consume {
                        b.effect.consume = true;
                    }
                }
                let fill = match (pa.fill, pb.fill) {
                    (l, r) if l == r => l,
                    (Fill::Empty, Fill::Full) if guard.is_some() => Fill::On(guard?.opposite()),
                    (Fill::Full, Fill::Empty) if guard.is_some() => Fill::On(guard?),
                    _ if kind != Destination::Slot || dst.param.is_some() => Fill::Full,
                    _ => return None,
                };
                dst.place = Some(Place { kind, fill });
            }
            if a.effect.forwarded != b.effect.forwarded {
                return None;
            }
            dst.effect.forwarded = a.effect.forwarded;
            if a.effect.owner != b.effect.owner
                && (a.effect.consume || a.released_when.is_some())
                && (b.effect.consume || b.released_when.is_some())
            {
                self.gap = Some((
                    x,
                    "Branches transfer the same allocation to different owners.",
                ));
                return None;
            }
            dst.effect.owner = a.effect.owner.or(b.effect.owner);
            if let Some((ra, rb)) = returns {
                let Some((always, when)) = join_exits(x, &a, ra, &b, rb) else {
                    self.gap=Some((x,"The same returned flag can leave different ownership states. Check the result on every exit."));
                    return None;
                };
                dst.effect.consume = always;
                dst.released_when = when;
            } else {
                if a.released_when != b.released_when {
                    return None;
                }
                dst.effect.consume = a.effect.consume && b.effect.consume;
                dst.released_when = if a.effect.consume == b.effect.consume {
                    a.released_when
                } else {
                    if a.released_when.is_some() {
                        return None;
                    }
                    let g = guard?;
                    Some(if a.effect.consume { g } else { g.opposite() })
                };
            }
        }
        Some(())
    }
}

// Project each normal exit onto the two possible values of the result.
// A value with two incompatible ownership states cannot be a contract.
fn join_exits(
    x: Ref,
    a: &Object,
    ra: Value,
    b: &Object,
    rb: Value,
) -> Option<(bool, Option<Guard>)> {
    let mut outcomes = [None; 2];
    for (o, value) in [(a, ra), (b, rb)] {
        for (i, slot) in outcomes.iter_mut().enumerate() {
            let on = i == 1;
            if matches!(value,Value::Truth(t) if t!=on) {
                continue;
            }
            let taken = if let Some(g) = o.released_when {
                let Value::Flag(test) = value else {
                    return None;
                };
                if g.key != test.key {
                    return None;
                }
                (g == test) == on
            } else {
                o.effect.consume
            };
            if slot.replace(taken).is_some_and(|old| old != taken) {
                return None;
            }
        }
    }
    match outcomes {
        [Some(a), Some(b)] if a != b => Some((false, Some(Guard::site(x, b)))),
        [a, b] => Some((a.or(b)?, None)),
    }
}
