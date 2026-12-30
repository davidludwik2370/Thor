//! A private arena can bound the lifetime of every row in a procedure. Check
//! a sequence of loops once under that invariant. Worklists are linear:
//! mutation is forbidden while iterating, and a move consumes its source.
use super::*;

const MAX_ROW: i32 = 1_000_000;
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fact {
    Number(Option<(i32, i32)>),
    Bool,
    Text,
    Error,
    Matrix(i32),
    Row,
    Work(bool),
}
use Fact::*;
type Locals = HashMap<String, Fact>;
struct Loops<'e, 'a, 's> {
    e: &'e mut Execution<'a, 's>,
    region: arenas::Region,
    writes: HashSet<String>,
    locked: Vec<String>,
    loops: usize,
    // A fresh linear worklist may collect at most one scalar per iteration.
    // Remember its declaration depth so repeated outer iterations cannot
    // silently accumulate multiple batches into the same worklist.
    empty_work: HashMap<String, usize>,
}
impl Execution<'_, '_> {
    pub(super) fn private_loops(
        &mut self,
        body: Ref,
        tail: &[NodeId],
        frame: &Frame,
        region: arenas::Region,
        depth: usize,
    ) -> Result<()> {
        let mut proof = Loops {
            e: self,
            region,
            writes: HashSet::new(),
            locked: vec![],
            loops: 0,
            empty_work: HashMap::new(),
        };
        let mut vars = Locals::new();
        for &id in tail {
            proof.writes(Ref { node: id, ..body }, depth + 1)?;
        }
        for (n, &v) in frame {
            proof.e.step(body, depth)?;
            let f = match v {
                Value::Int(i) => Number(Some((i, i))),
                Value::UnknownInt => Number(None),
                Value::Bool(_) | Value::UnknownBool => Bool,
                Value::Text => Text,
                Value::Slice { id, len, .. }
                    if !proof.e.released(id) && proof.e.allocations[id].region == Some(region) =>
                {
                    let buffer = &proof.e.allocations[id];
                    if buffer.len > MAX_ROW as usize {
                        continue;
                    }
                    if !matches!(buffer.elements, values::Elements::Integers | values::Elements::Slices | values::Elements::DynamicRows) {
                        continue;
                    }
                    if buffer.elements == values::Elements::Integers {
                        Row
                    } else {
                        // Check even rows reachable through a second alias. An
                        // uninitialized header denotes the empty slice.
                        let rows: Vec<_> = buffer.entries.values().copied().collect();
                        let mut live = true;
                        for row in rows {
                            proof.e.step(body, depth + 1)?;
                            live &= match row {
                                Value::EmptyRow => true,
                                Value::GrowingRow(j) => {
                                    proof.e.growing_rows[j].region == region
                                        && !proof.e.growing_rows[j].superseded
                                        && proof.e.growing_rows[j].maximum <= MAX_ROW as usize
                                }
                                Value::Slice { id, .. } => {
                                    proof.e.allocations[id].region == Some(region)
                                        && !proof.e.released(id)
                                        && proof.e.allocations[id].elements
                                            == values::Elements::Integers
                                        && proof.e.allocations[id].len <= MAX_ROW as usize
                                }
                                _ => false,
                            };
                        }
                        if !live {
                            continue;
                        }
                        Matrix(len as i32)
                    }
                }
                _ => continue,
            };
            vars.insert(n.clone(), proof.widen(n, f));
        }
        for &id in tail {
            if !comment_group(&proof.e.r.sources[body.file], id) {
                proof.stmt(Ref { node: id, ..body }, &mut vars, depth + 1)?;
            }
        }
        Ok(())
    }
}
impl Loops<'_, '_, '_> {
    fn bad(&self, a: Ref) -> Stop {
        self.e.gap(a,"The arena loop proof needs a live row, an exclusive worklist, and checked non-escaping operations here.")
    }
    fn writes(&mut self, a: Ref, d: usize) -> Result<()> {
        self.e.step(a, d)?;
        if self.e.kind(a) == "Assignment" {
            for lhs in self.e.list(a, "lhs") {
                if self.e.kind(lhs) == "Ident" {
                    self.writes.insert(self.e.text(lhs).into());
                }
            }
        }
        let s = &self.e.r.sources[a.file];
        for &node in &*s.node(a.node).children {
            self.writes(Ref { node, ..a }, d + 1)?;
        }
        Ok(())
    }
    fn widen(&self, n: &str, v: Fact) -> Fact {
        if matches!(v, Number(_)) && self.writes.contains(n) {
            Number(None)
        } else {
            v
        }
    }
    fn add(&self, a: Ref, v: Fact, vars: &mut Locals) -> Result<()> {
        let n = self.e.text(a);
        let v = self.widen(n, v);
        // Shadowed numeric locals carry no owner. Keep the binding only
        // when both scopes have the same invariant at their boundary.
        if self.e.kind(a) != "Ident"
            || n == "_"
            || vars
                .get(n)
                .is_some_and(|old| !matches!((old, v), (Number(None), Number(None))))
        {
            return Err(self.bad(a));
        }
        vars.insert(n.into(), v);
        Ok(())
    }
    // No transfer to an outer binding may change its validity on just one
    // path or iteration. Scalars assigned anywhere in the tail were widened.
    fn scope(&mut self, at: Ref, vars: &Locals, d: usize, extra: &[(Ref, Fact)]) -> Result<()> {
        let mut inner = Locals::with_capacity(vars.len() + extra.len());
        for (n, v) in vars {
            self.e.step(at, d)?;
            inner.insert(n.clone(), *v);
        }
        for &(n, v) in extra {
            if self.e.kind(n) != "Ident" || self.e.text(n) != "_" {
                self.add(n, v, &mut inner)?;
            }
        }
        let s = &self.e.r.sources[at.file];
        let items = match self.e.kind(at) {
            "Block" => &*s.node(at.node).children,
            "Case" => s.group(at.node, "body"),
            _ => return Err(self.bad(at)),
        };
        if self.e.role(at, "label").is_some() {
            return Err(self.bad(at));
        }
        for &node in items {
            if !comment_group(s, node) {
                self.stmt(Ref { node, ..at }, &mut inner, d + 1)?;
            }
        }
        if vars.iter().any(|(n, v)| inner.get(n) != Some(v)) {
            return Err(self.bad(at));
        }
        Ok(())
    }
    fn number(&mut self, a: Ref, vars: &Locals, d: usize) -> Result<Option<(i32, i32)>> {
        if let Number(bounds) = self.expr(a, vars, d)? {
            Ok(bounds)
        } else {
            Err(self.bad(a))
        }
    }
    fn expr(&mut self, a: Ref, vars: &Locals, d: usize) -> Result<Fact> {
        let result = self.expr_proof(a, vars, d);
        if result.is_ok() { self.e.coverage.checked(a); }
        result
    }
    fn expr_proof(&mut self, a: Ref, vars: &Locals, d: usize) -> Result<Fact> {
        self.e.step(a, d)?;
        let s = &self.e.r.sources[a.file];
        let n = s.node(a.node);
        match n.kind.as_str() {
            "Ident" => vars
                .get(self.e.text(a))
                .copied()
                .filter(|v| *v != Work(false))
                .or_else(|| {
                    (self.e.r.native_builtin(a, "true") || self.e.r.native_builtin(a, "false"))
                        .then_some(Bool)
                })
                .ok_or_else(|| self.bad(a)),
            "Literal" => match n.op.as_str() {
                "integer" => {
                    let i = self.e.text(a).parse().map_err(|_| self.bad(a))?;
                    Ok(Number(Some((i, i))))
                }
                "rune" => Ok(Number(None)),
                "string" => Ok(Text),
                _ => Err(self.bad(a)),
            },
            "OrPanic" => {
                let call = self.e.field(a, "expr")?;
                self.runes_to_string(call, vars, d + 1)?;
                Ok(Text)
            }
            "Paren" => self.expr(self.e.field(a, "expr")?, vars, d + 1),
            "Unary" => {
                let x = self.expr(self.e.field(a, "expr")?, vars, d + 1)?;
                match (n.op.as_str(), x) {
                    ("!", Bool) => Ok(Bool),
                    ("-", Number(v)) => {
                        Ok(Number(v.and_then(|(l, h)| {
                            Some((h.checked_neg()?, l.checked_neg()?))
                        })))
                    }
                    _ => Err(self.bad(a)),
                }
            }
            "Binary" => {
                let x = self.expr(self.e.field(a, "left")?, vars, d + 1)?;
                let y = self.expr(self.e.field(a, "right")?, vars, d + 1)?;
                match (x, y, n.op.as_str()) {
                    (Number(_), Number(_), "==" | "!=" | "<" | ">" | "<=" | ">=")
                    | (Bool, Bool, "&&" | "||" | "==" | "!=") => Ok(Bool),
                    (Number(x), Number(y), op @ ("+" | "-" | "*" | "/" | "%")) => {
                        let b = x.zip(y).and_then(|((l, h), (a, b))| match op {
                            "+" => Some((l.checked_add(a)?, h.checked_add(b)?)),
                            "-" => Some((l.checked_sub(b)?, h.checked_sub(a)?)),
                            _ => None,
                        });
                        Ok(Number(b))
                    }
                    _ => Err(self.bad(a)),
                }
            }
            "Ternary" => {
                if self.expr(self.e.field(a, "cond")?, vars, d + 1)? != Bool {
                    return Err(self.bad(a));
                }
                let x = self.expr(self.e.field(a, "x")?, vars, d + 1)?;
                let y = self.expr(self.e.field(a, "y")?, vars, d + 1)?;
                match (x, y) {
                    (Number(_), Number(_)) => Ok(Number(None)),
                    (Bool, Bool) => Ok(Bool),
                    _ => Err(self.bad(a)),
                }
            }
            "Index" | "Slice" => {
                let base = self.expr(self.e.field(a, "expr")?, vars, d + 1)?;
                for key in ["index", "low", "high"] {
                    if let Some(i) = self.e.role(a, key) {
                        self.number(i, vars, d + 1)?;
                    }
                }
                if n.kind == "Slice" {
                    return match base {
                        Matrix(_) | Row => Ok(base),
                        _ => Err(self.bad(a)),
                    };
                }
                match base {
                    Matrix(_) => Ok(Row),
                    Row | Work(true) => Ok(Number(None)),
                    _ => Err(self.bad(a)),
                }
            }
            "Call" => {
                let c = self.e.field(a, "callee")?;
                let args = self.e.list(a, "args");
                match args.as_slice() {
                    [x] if self.e.r.native_builtin(c, "len") => match self.expr(*x, vars, d + 1)? {
                        Matrix(h) => Ok(Number(Some((0, h)))),
                        Row => Ok(Number(Some((0, MAX_ROW)))),
                        Work(true) => Ok(Number(None)),
                        _ => Err(self.bad(a)),
                    },
                    [x] if self.e.r.native_builtin(c, "string")
                        && self.expr(*x, vars, d + 1)? == Text =>
                    {
                        Ok(Text)
                    }
                    [ty, count]
                        if self.e.r.native_builtin(c, "make")
                            && self.e.slice_rows(*ty, d + 1)? == values::Elements::Integers =>
                    {
                        let b = self.number(*count, vars, d + 1)?;
                        if !b.is_some_and(|(lo, hi)| lo >= 0 && hi <= MAX_ROW) {
                            return Err(self.e.gap(
                                *count,
                                "The allocated row length needs a nonnegative upper bound.",
                            ));
                        }
                        self.e.observe_allocation(a, Some(self.region));
                        Ok(Row)
                    }
                    _ => Err(self.bad(a)),
                }
            }
            _ => Err(self.bad(a)),
        }
    }
    fn runes_to_string(&mut self, call: Ref, vars: &Locals, d: usize) -> Result<()> {
        if self.e.kind(call) != "Call" || !self.e.role(call, "callee").is_some_and(|c|
            self.e.r.library_member(c, "core:unicode/utf8").as_deref() == Some("runes_to_string")) {
            return Err(self.bad(call));
        }
        // Four bytes per rune at most, including on a 32-bit target.
        let args = self.e.list(call, "args");
        if matches!(args.as_slice(), [row] if self.expr(*row, vars, d + 1)? == Row) { Ok(()) }
        else { Err(self.bad(call)) }
    }
    fn stmt(&mut self, a: Ref, vars: &mut Locals, d: usize) -> Result<()> {
        let result = self.stmt_proof(a, vars, d);
        if result.is_ok() { self.e.coverage.checked(a); }
        result
    }
    fn stmt_proof(&mut self, a: Ref, vars: &mut Locals, d: usize) -> Result<()> {
        self.e.step(a, d)?;
        let s = &self.e.r.sources[a.file];
        let n = s.node(a.node);
        match n.kind.as_str() {
            "Block" => return self.scope(a, vars, d + 1, &[]),
            "Declaration" => {
                let names = self.e.list(a, "names");
                let vals = self.e.list(a, "values");
                if !plain_local_attributes(s, a.node)
                    || !crate::scoped::names(s, a.node).is_empty()
                    || n.data["using_field"] == true
                {
                    return Err(self.bad(a));
                }
                match (names.as_slice(), vals.as_slice(), self.e.role(a, "type")) {
                    ([name], [], Some(t))
                        if self.e.kind(t) == "DynamicArrayType"
                            && self.e.role(t, "capacity").is_none()
                            && self.e.role(t, "elem").is_some_and(|v| {
                                self.e.r.native_builtin(v, "int")
                                    || self.e.r.native_builtin(v, "rune")
                            }) =>
                    {
                        self.add(*name, Work(true), vars)?;
                        self.empty_work
                            .insert(self.e.text(*name).into(), self.loops);
                    }
                    ([name], [v], None) => {
                        let x = self.expr(*v, vars, d + 1)?;
                        if matches!(x, Work(_)) {
                            return Err(self.bad(*v));
                        }
                        self.add(*name, x, vars)?;
                    }
                    ([text, err], [call], None) => {
                        self.runes_to_string(*call, vars, d + 1)?;
                        self.add(*text, Text, vars)?;
                        if self.e.text(*err) != "_" {
                            self.add(*err, Error, vars)?;
                        }
                    }
                    _ => return Err(self.bad(a)),
                }
            }
            "Assignment" => {
                let lhs = self.e.list(a, "lhs");
                let rhs = self.e.list(a, "rhs");
                let ([l], [r]) = (lhs.as_slice(), rhs.as_slice()) else {
                    return Err(self.bad(a));
                };
                if self.e.kind(*l) == "Ident" && self.e.text(*l) == "_" && n.op == "=" {
                    self.expr(*r, vars, d + 1)?;
                    return Ok(());
                }
                let x = self.expr(*r, vars, d + 1)?;
                if self.e.kind(*l) == "Ident"
                    && matches!(vars.get(self.e.text(*l)), Some(Work(false)))
                    && x == Work(true)
                    && self.e.kind(*r) == "Ident"
                    && n.op == "="
                {
                    let source = self.e.text(*r);
                    if self.locked.iter().any(|v| v == source) {
                        return Err(self.bad(*r));
                    }
                    self.empty_work.remove(source);
                    self.empty_work.remove(self.e.text(*l));
                    vars.insert(source.into(), Work(false));
                    vars.insert(self.e.text(*l).into(), Work(true));
                    return Ok(());
                }
                if !matches!(self.e.kind(*l), "Index" | "Ident") {
                    return Err(self.bad(*l));
                }
                let place = self.expr(*l, vars, d + 1)?;
                if !matches!(
                    (place, x, n.op.as_str()),
                    (Number(_), Number(_), "=" | "+=" | "-=") | (Bool, Bool, "=") | (Row, Row, "=")
                ) {
                    return Err(self.bad(a));
                }
            }
            "ExpressionStatement" => {
                let call = self.e.field(a, "expr")?;
                if self.e.kind(call) != "Call" {
                    return Err(self.bad(a));
                }
                let c = self.e.field(call, "callee")?;
                let args = self.e.list(call, "args");
                if self.e.r.native_builtin(c, "append") || self.e.r.native_builtin(c, "delete") {
                    let dest = match args.as_slice() {
                        [ptr, val]
                            if self.e.r.native_builtin(c, "append")
                                && self.e.kind(*ptr) == "Unary"
                                && s.node(ptr.node).op == "&" =>
                        {
                            self.number(*val, vars, d + 1)?;
                            self.e.field(*ptr, "expr")?
                        }
                        [dst] if self.e.r.native_builtin(c, "delete") => *dst,
                        _ => return Err(self.bad(call)),
                    };
                    let name = self.e.text(dest);
                    if self.e.kind(dest) != "Ident"
                        || vars.get(name) != Some(&Work(true))
                        || self.locked.iter().any(|v| v == name)
                    {
                        return Err(self.e.gap(call,"This operation may invalidate a worklist while it is borrowed, or use a released owner."));
                    }
                    let born = self.empty_work.remove(name);
                    if args.len() == 1 {
                        vars.insert(name.into(), Work(false));
                    } else if !born.is_some_and(|b| b >= self.loops.saturating_sub(1)) {
                        return Err(self.e.gap(call,"Vet cannot bound growth into this worklist across repeated iterations."));
                    }
                    if args.len() == 2 { self.e.observe_allocation(call, Some(self.region)); }
                } else if super::super::startup::output(self.e.r, c).is_some() {
                    for v in args {
                        if !matches!(self.expr(v, vars, d + 1)?, Number(_) | Bool | Text) {
                            return Err(self.bad(v));
                        }
                    }
                } else {
                    return Err(self.bad(call));
                }
                self.e.coverage.checked(call);
            }
            "Range" => {
                if self.e.role(a, "init").is_some()
                    || self.e.role(a, "value_type").is_some()
                    || self.e.role(a, "index_type").is_some()
                    || self.e.role(a, "label").is_some()
                    || !matches!(n.op.as_str(), "" | "reverse")
                {
                    return Err(self.bad(a));
                }
                let range = self.e.field(a, "expr")?;
                let f = self.expr(range, vars, d + 1)?;
                let (item, index) = match f {
                    Matrix(h) => (Row, Number(Some((0, (h - 1).max(0))))),
                    Row => (Number(None), Number(Some((0, MAX_ROW - 1)))),
                    Work(true) => (Number(None), Number(Some((0, MAX_ROW - 1)))),
                    _ => return Err(self.bad(range)),
                };
                let names = self.e.list(a, "names");
                if names.is_empty() || names.len() > 2 {
                    return Err(self.bad(a));
                }
                let mut val = names[0];
                if self.e.kind(val) == "Unary" && s.node(val.node).op == "&" {
                    val = self.e.field(val, "expr")?;
                }
                let mut extra = vec![(val, item)];
                if let Some(&i) = names.get(1) {
                    extra.push((i, index));
                }
                if f == Work(true) {
                    if self.e.kind(range) != "Ident" {
                        return Err(self.bad(range));
                    }
                    self.locked.push(self.e.text(range).into());
                }
                self.loops += 1;
                self.scope(self.e.field(a, "body")?, vars, d + 1, &extra)?;
                self.loops -= 1;
                if f == Work(true) {
                    self.locked.pop();
                }
            }
            "If" => {
                if self.e.role(a, "init").is_some()
                    || self.e.role(a, "label").is_some()
                    || self.expr(self.e.field(a, "cond")?, vars, d + 1)? != Bool
                {
                    return Err(self.bad(a));
                }
                for key in ["body", "else"] {
                    if let Some(b) = self.e.role(a, key) {
                        self.scope(b, vars, d + 1, &[])?;
                    }
                }
            }
            "Switch" => {
                if self.e.role(a, "init").is_some() || self.e.role(a, "label").is_some() {
                    return Err(self.bad(a));
                }
                self.number(self.e.field(a, "expr")?, vars, d + 1)?;
                let cases = self.e.field(a, "body")?;
                for &node in &*s.node(cases.node).children {
                    if comment_group(s, node) {
                        continue;
                    }
                    let arm = Ref { node, ..a };
                    if self.e.kind(arm) != "Case" {
                        return Err(self.bad(arm));
                    }
                    for cond in self.e.list(arm, "types") {
                        self.number(cond, vars, d + 1)?;
                    }
                    self.scope(arm, vars, d + 1, &[])?;
                }
            }
            _ if self.e.text(a) == "continue"
                && n.op == "continue"
                && self.loops > 0
                && !vars.values().any(|v| *v == Work(false)) => {}
            _ => return Err(self.bad(a)),
        }
        Ok(())
    }
}
impl Execution<'_, '_> {
    // An iteration-private allocation followed solely by its matching
    // cleanup is the identity on caller storage. Both a nil result and a
    // successful allocation have that postcondition. Check the complete
    // body and symbol bindings before merging these outcomes.
    pub(super) fn scratch_loop(&self, body: Ref) -> Option<(Ref, Ref)> {
        if self.read_only || self.arenas.ambient.is_some() || self.kind(body) != "Block" {
            return None;
        }
        let s = &self.r.sources[body.file];
        let at = |node| Ref { node, ..body };
        let [decl, tail] = s.node(body.node).children.as_ref() else {
            return None;
        };
        let d = s.node(*decl);
        if d.kind != "Declaration"
            || !(d.mutable || d.immutable)
            || d.data["using_field"] == true
            || s.role(*decl, "type").is_some()
            || !s.group(*decl, "attributes").is_empty()
            || !crate::scoped::names(s, *decl).is_empty()
        {
            return None;
        }
        let [name] = s.group(*decl, "names") else {
            return None;
        };
        let [make] = s.group(*decl, "values") else {
            return None;
        };
        let builtin = |call, key| {
            s.node(call).kind == "Call"
                && !s.node(call).spans.contains_key("ellipsis")
                && s.role(call, "callee")
                    .is_some_and(|c| self.r.native_builtin(at(c), key))
        };
        let local = self.r.symbol(at(*name))?;
        let on_local = |call, key| {
            builtin(call, key)
                && matches!(s.group(call,"args"),[v]
            if s.node(*v).kind=="Ident" && self.r.symbol(at(*v))==Some(local))
        };
        if !builtin(*make, "make") {
            return None;
        }
        let [ty, count] = s.group(*make, "args") else {
            return None;
        };
        if !values::slice_rows(self.r, at(*ty))?.flat()
            || s.node(*count).kind != "Literal"
            || !(1..=MAX_ROW).contains(&s.text(*count).parse::<i32>().ok()?)
        {
            return None;
        }
        let cleanup = if s.node(*tail).kind == "If" {
            if s.role(*tail, "init").is_some() || s.role(*tail, "else").is_some() {
                return None;
            }
            let test = s.role(*tail, "cond")?;
            if s.node(test).kind != "Binary"
                || s.node(test).op != ">"
                || !on_local(s.role(test, "left")?, "len")
                || s.text(s.role(test, "right")?) != "0"
            {
                return None;
            }
            let arm = s.role(*tail, "body")?;
            if s.node(arm).kind != "Block" {
                return None;
            }
            let [stmt] = s.node(arm).children.as_ref() else {
                return None;
            };
            *stmt
        } else {
            *tail
        };
        if s.node(cleanup).kind != "ExpressionStatement" {
            return None;
        }
        let call = s.role(cleanup, "expr")?;
        on_local(call, "delete").then_some((at(*make), at(call)))
    }
}
