//! A straight-line graph proof. Stack nodes use declaration identities. After
//! publication the edge table is frozen, so the same table describes every
//! independent copy, including cycles. A projection carries the copy's region
//! even through interior pointers. Only scalar contents may change.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    Record(NodeId),
    Link(NodeId),
    Table(NodeId),
    MaybeLink,
    Words,
    Interior,
    Text,
    Scalar,
    CloneStatus(NodeId),
    FreeStatus(NodeId),
    Root(NodeId),
    Nil,
}
use Part::*;

#[derive(Clone, Copy)]
struct View {
    part: Part,
    region: Option<NodeId>,
}
impl View {
    fn local(part: Part) -> Self {
        Self { part, region: None }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    Pending,
    Live,
    Released,
    Closed,
}

#[derive(Default)]
struct Graph {
    names: HashMap<String, View>,
    fields: HashMap<NodeId, HashMap<String, Part>>,
    tables: HashSet<NodeId>,
    published_tables: HashSet<NodeId>,
    copies: HashMap<NodeId, State>,
}

impl Check<'_, '_> {
    pub(super) fn clone_graph(&mut self, body: Ref) -> bool {
        let s = &self.r.sources[body.file];
        let mut g = Graph::default();
        for &node in &s.node(body.node).children {
            let at = Ref { node, ..body };
            if !comment_group(s, node)
                && (!self.step(at, 1) || self.graph_stmt(&mut g, at).is_none())
            {
                return false;
            }
        }
        if g.copies.is_empty()
            || !g.tables.is_empty()
            || g.copies.values().any(|&state| state != State::Closed)
        {
            return false;
        }
        for &node in g.copies.keys() {
            let origin = Ref { node, ..body };
            self.coverage.checked(origin);
            if let Some(credit @ None) = self.coverage.reclaimed.get_mut(&origin) {
                *credit = Some(true);
            }
        }
        self.uses_runtime = true;
        true
    }

    fn graph_view(&mut self, g: &Graph, at: Ref, depth: usize) -> Option<View> {
        self.step(at, depth).then_some(())?;
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let r = |node| Ref { node, ..at };
        let child = |key| s.role(at.node, key).map(r);
        let base = |this: &mut Self| this.graph_view(g, child("expr")?, depth + 1);
        match n.kind.as_str() {
            "Ident" if self.r.native_builtin(at, "nil") => Some(View::local(Nil)),
            "Ident" => {
                let v = *g.names.get(s.text(at.node))?;
                if let Some(id) = v.region {
                    if g.copies.get(&id) != Some(&State::Live) {
                        return None;
                    }
                }
                Some(v)
            }
            "Literal" if n.op == "string" => Some(View::local(Text)),
            "Literal" if self.shapes.literal(at, depth + 1) => Some(View::local(Scalar)),
            "ImplicitSelector" => Some(View::local(Scalar)),
            "Selector" if n.op == "." => {
                let v = base(self)?;
                let (Root(id) | Link(id) | Record(id)) = v.part else {
                    return None;
                };
                let part = *g.fields.get(&id)?.get(s.text(child("field")?.node))?;
                Some(View { part, ..v })
            }
            "Unary" if n.op == "&" => {
                let x = child("expr")?;
                if s.node(x.node).kind == "Index" {
                    // A map index is never stable element storage.
                    let arr = self.graph_view(g, r(s.role(x.node, "expr")?), depth + 1)?;
                    if arr.part == Words
                        && self.shapes.literal(r(s.role(x.node, "index")?), depth + 1)
                    {
                        return Some(View {
                            part: Interior,
                            ..arr
                        });
                    }
                    return None;
                }
                let v = base(self)?;
                let Record(id) = v.part else { return None };
                Some(View {
                    part: Link(id),
                    ..v
                })
            }
            "Index" => {
                let v = base(self)?;
                let key = child("index")?;
                match v.part {
                    Words if self.shapes.literal(key, depth + 1) => Some(View::local(Scalar)),
                    // Even a previously inserted key can be absent. Permit
                    // pointer comparisons but never dereference this result.
                    Table(_) if self.shapes.constant_text(key, depth + 1) => Some(View {
                        part: MaybeLink,
                        ..v
                    }),
                    _ => None,
                }
            }
            "Slice" => {
                let v = base(self)?;
                (v.part == Words
                    && ["low", "high", "max"]
                        .iter()
                        .all(|k| child(k).is_none_or(|b| self.shapes.literal(b, depth + 1))))
                .then_some(v)
            }
            "Deref" if base(self)?.part == Interior => Some(View::local(Scalar)),
            "Binary" if matches!(n.op.as_str(), "==" | "!=" | "&&" | "||") => {
                for key in ["left", "right"] {
                    let v = self.graph_view(g, child(key)?, depth + 1)?;
                    if matches!(v.part, Record(_) | Table(_) | Words) {
                        return None;
                    }
                }
                Some(View::local(Scalar))
            }
            _ => None,
        }
    }

    fn graph_record(
        &mut self,
        g: &mut Graph,
        ty: Ref,
        id: NodeId,
        fields: &[NodeId],
    ) -> Option<View> {
        let decl = self.record_definition(ty, 2)?;
        let src = &self.r.sources[decl.file];
        if src.node(decl.node).kind != "StructType"
            || src.role(decl.node, "params").is_some()
            || has_directive(src.text(decl.node), &[])
        {
            return None;
        }
        for &field in &src.node(src.role(decl.node, "fields")?).children {
            if comment_group(src, field) {
                continue;
            }
            if !self.step(
                Ref {
                    node: field,
                    ..decl
                },
                3,
            ) || src.node(field).kind != "Field"
                || src.node(field).data["using_field"] == true
                || src.role(field, "default").is_some()
                || !src.group(field, "attributes").is_empty()
            {
                return None;
            }
        }
        let s = &self.r.sources[ty.file];
        let mut parts = HashMap::new();
        for &node in fields {
            if s.node(node).kind != "FieldValue" {
                return None;
            }
            let key = s.role(node, "field")?;
            if s.node(key).kind != "Ident" {
                return None;
            }
            let v = self.graph_view(
                g,
                Ref {
                    node: s.role(node, "value")?,
                    ..ty
                },
                3,
            )?;
            // Reject implicit boxing and other type-changing projections.
            let field = self.record_field(decl, s.text(key), 4)?;
            let t = &self.r.sources[field.file];
            let ok = match v.part {
                Scalar => values::number(self.r, field),
                Text => self.r.native_builtin(field, "string"),
                Words => self.flat_slice_type(field, 4),
                Link(_) | Interior => t.node(field.node).kind == "PointerType",
                Table(_) => t.node(field.node).kind == "MapType",
                _ => false,
            };
            if !ok || v.region.is_some() {
                return None;
            }
            if let Table(id) = v.part {
                // Growing through a copied header could invalidate the
                // original. Require all insertions before publication.
                g.published_tables.insert(id);
            }
            parts.insert(s.text(key).to_owned(), v.part);
        }
        g.fields.insert(id, parts);
        Some(View::local(Record(id)))
    }

    fn graph_stmt(&mut self, g: &mut Graph, at: Ref) -> Option<()> {
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let r = |node| Ref { node, ..at };
        let group = |key| s.group(at.node, key);
        match n.kind.as_str() {
            "Declaration"
                if plain_local_attributes(s, at.node)
                    && crate::scoped::names(s, at.node).is_empty() =>
            {
                let names = group("names");
                if names.iter().any(|&id| {
                    s.node(id).kind != "Ident"
                        || s.text(id) == "_"
                        || g.names.contains_key(s.text(id))
                }) {
                    return None;
                }
                let &id = names.first()?;
                let name = s.text(id);
                let value = match (s.role(at.node, "type"), group("values")) {
                    (Some(t), []) => self.graph_record(g, r(t), id, &[])?,
                    (None, [v]) => {
                        let v = *v;
                        let node = s.node(v);
                        if node.kind == "StructType"
                            && !n.mutable
                            && !n.immutable
                            && names.len() == 1
                        {
                            return Some(());
                        }
                        if !(n.mutable || n.immutable) {
                            return None;
                        }
                        match node.kind.as_str() {
                            "Compound" => {
                                let elems = s.group(v, "elems");
                                if self.shapes.table(r(v), 3)
                                    || self.fixed_literal(r(v))
                                        && s.role(v, "type")
                                            .is_none_or(|ty| self.shapes.plain(r(ty), 3))
                                        && elems.iter().all(|&e| self.shapes.literal(r(e), 3))
                                {
                                    View::local(Words)
                                } else {
                                    self.graph_record(g, r(s.role(v, "type")?), id, elems)?
                                }
                            }
                            "Call" => {
                                let callee = r(s.role(v, "callee")?);
                                let [arg] = s.group(v, "args") else {
                                    return None;
                                };
                                if self.r.native_builtin(callee, "make")
                                    && s.node(*arg).kind == "MapType"
                                    && self.r.native_builtin(r(s.role(*arg, "key")?), "string")
                                    && s.node(s.role(*arg, "value")?).kind == "PointerType"
                                {
                                    g.tables.insert(id);
                                    View::local(Table(id))
                                } else {
                                    let a = self.graph_view(g, r(*arg), 3)?;
                                    match crate::evaluation::library_member(
                                        self.r,
                                        callee,
                                        "thor:basic",
                                    )?
                                    .as_str()
                                    {
                                        "deepclone" if names.len() == 2 && a.region.is_none() => {
                                            let Link(source) = a.part else { return None };
                                            g.copies.insert(v, State::Pending);
                                            g.names.insert(
                                                name.to_owned(),
                                                View {
                                                    part: Root(source),
                                                    region: Some(v),
                                                },
                                            );
                                            g.names.insert(
                                                s.text(names[1]).to_owned(),
                                                View::local(CloneStatus(v)),
                                            );
                                            return Some(());
                                        }
                                        "deepfree" if matches!(a.part, Root(_)) => {
                                            let region = a.region?;
                                            g.copies.insert(region, State::Released);
                                            self.coverage.checked(r(v));
                                            View::local(FreeStatus(region))
                                        }
                                        _ => return None,
                                    }
                                }
                            }
                            _ => {
                                let alias = self.graph_view(g, r(v), 2)?;
                                // A value copy of a record has a new identity.
                                if matches!(
                                    alias.part,
                                    Record(_) | Table(_) | CloneStatus(_) | FreeStatus(_)
                                ) {
                                    return None;
                                }
                                alias
                            }
                        }
                    }
                    _ => return None,
                };
                if names.len() != 1 {
                    return None;
                }
                g.names.insert(name.to_owned(), value);
            }
            "Assignment" if n.op == "=" => {
                let ([lhs], [rhs]) = (group("lhs"), group("rhs")) else {
                    return None;
                };
                let val = self.graph_view(g, r(*rhs), 2)?;
                match s.node(*lhs).kind.as_str() {
                    "Ident" if val.part == Nil => {
                        let entry = g.names.get_mut(s.text(*lhs))?;
                        if g.copies.get(&entry.region?) != Some(&State::Closed) {
                            return None;
                        }
                        *entry = val;
                    }
                    "Deref" if val.part == Scalar => {
                        if self.graph_view(g, r(s.role(*lhs, "expr")?), 2)?.part != Interior {
                            return None;
                        }
                    }
                    "Selector" | "Index" if g.copies.is_empty() && matches!(val.part, Link(_)) => {
                        let target = self.graph_view(g, r(s.role(*lhs, "expr")?), 2)?;
                        match target.part {
                            Record(id) => {
                                let key = s.role(*lhs, "field")?;
                                g.fields
                                    .get_mut(&id)?
                                    .insert(s.text(key).to_owned(), val.part);
                            }
                            Table(id)
                                if !g.published_tables.contains(&id)
                                    && self.shapes.constant_text(r(s.role(*lhs, "index")?), 2) => {}
                            _ => return None,
                        }
                    }
                    _ => return None,
                }
            }
            "Defer" | "ExpressionStatement" => {
                let stmt = if n.kind == "Defer" {
                    s.role(at.node, "stmt")?
                } else {
                    at.node
                };
                let call = s.role(stmt, "expr")?;
                if s.node(stmt).kind != "ExpressionStatement" || s.node(call).kind != "Call" {
                    return None;
                }
                let callee = r(s.role(call, "callee")?);
                let args = s.group(call, "args");
                if n.kind == "Defer" {
                    let [arg] = args else { return None };
                    let v = self.graph_view(g, r(*arg), 2)?;
                    let Table(id) = v.part else { return None };
                    if v.region.is_some()
                        || !self.r.native_builtin(callee, "delete")
                        || !g.tables.remove(&id)
                    {
                        return None;
                    }
                } else {
                    startup::output(self.r, callee)?;
                    for &arg in args {
                        if !matches!(self.graph_view(g, r(arg), 2)?.part, Scalar | Text | Words) {
                            return None;
                        }
                    }
                }
            }
            "If" if s.role(at.node, "init").is_none() && s.role(at.node, "else").is_none() => {
                let body = s.role(at.node, "body")?;
                let [stop] = s.node(body).children.as_ref() else {
                    return None;
                };
                let call = s.role(*stop, "expr")?;
                if s.node(body).kind != "Block"
                    || s.node(*stop).kind != "ExpressionStatement"
                    || s.node(call).kind != "Call"
                    || !self.r.native_builtin(r(s.role(call, "callee")?), "panic")
                    || !matches!(s.group(call,"args"),[v] if s.node(*v).kind=="Literal" && s.node(*v).op=="string")
                {
                    return None;
                }
                self.graph_guard(g, r(s.role(at.node, "cond")?), 2)?;
            }
            _ => return None,
        }
        Some(())
    }

    // Only a mandatory, terminating guard can establish a result fact.
    // On failure of a free, the region can already be partially destroyed.
    fn graph_guard(&mut self, g: &mut Graph, at: Ref, depth: usize) -> Option<()> {
        self.step(at, depth).then_some(())?;
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        if n.kind == "Binary" {
            let left = Ref {
                node: s.role(at.node, "left")?,
                ..at
            };
            let right = Ref {
                node: s.role(at.node, "right")?,
                ..at
            };
            if n.op == "||" {
                self.graph_guard(g, left, depth + 1)?;
                return self.graph_guard(g, right, depth + 1);
            }
            if n.op == "!=" && s.node(left.node).kind == "Ident" {
                if let Some(v) = g.names.get(s.text(left.node)) {
                    if let CloneStatus(id) | FreeStatus(id) = v.part {
                        if s.node(right.node).kind == "ImplicitSelector"
                            && s.text(right.node) == ".None"
                        {
                            let state = g.copies.get_mut(&id)?;
                            *state = match (v.part, *state) {
                                (CloneStatus(_), State::Pending) => State::Live,
                                (FreeStatus(_), State::Released) => State::Closed,
                                _ => return None,
                            };
                            return Some(());
                        }
                    } else if matches!(v.part, Root(_)) && self.r.native_builtin(right, "nil") {
                        let state = g.copies.get_mut(&v.region?)?;
                        if *state != State::Pending {
                            return None;
                        }
                        *state = State::Closed;
                        return Some(());
                    }
                }
            }
        }
        self.graph_view(g, at, depth + 1).map(|_| ())
    }
}
