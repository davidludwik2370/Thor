//! Aggregate bindings are immutable snapshots of headers. A shallow copy
//! shares the backing identities, but replacing a field updates only that
//! binding. Procedure summaries name leaves relative to their formal.
use super::*;

#[derive(Clone)]
pub(super) struct Pack {
    pub dynamic: bool,
    pub ty: Option<Ref>,
    pub items: Vec<(String, Value)>,
}

impl State {
    pub(super) fn pack(&mut self, ty: Option<Ref>, items: Vec<(String, Value)>) -> Value {
        let id = self.packs.len();
        let dynamic = items.iter().any(|(_, v)| match *v {
            Value::Pack(i) => self.packs[i].dynamic,
            Value::Buffer(v) => v.whole && self.objects[v.id].dynamic,
            _ => false,
        });
        self.packs.push(Rc::new(Pack { dynamic, ty, items }));
        Value::Pack(id)
    }
    pub(super) fn field(&self, v: Value, key: &str) -> Option<Value> {
        let Value::Pack(i) = v else { return None };
        let p = self.packs.get(i)?;
        p.ty?;
        Some(p.items.iter().find(|(name, _)| name == key)?.1)
    }
}

impl Proof<'_, '_, '_> {
    pub(super) fn type_definition(&self, mut ty: Ref) -> Option<Ref> {
        let mut seen = HashSet::new();
        loop {
            let s = &self.r.sources[ty.file];
            match s.node(ty.node).kind.as_str() {
                "StructType" | "ProcedureType" => return Some(ty),
                "Ident" | "Selector" => {
                    let id = self.r.symbol(ty)?;
                    let sym = &self.r.symbols[id];
                    if !sym.constant
                        || sym.parameter
                        || sym.result
                        || seen.len() >= values::NESTING_LIMIT
                        || !seen.insert(id)
                    {
                        return None;
                    }
                    ty = Ref {
                        node: sym.value?,
                        ..sym.reference
                    };
                }
                _ => return None,
            }
        }
    }
    fn field_types(&mut self, ty: Ref, d: usize) -> Option<Vec<(String, Ref)>> {
        self.step(ty, d)?;
        let s = &self.r.sources[ty.file];
        if s.node(ty.node).kind != "StructType"
            || s.role(ty.node, "params").is_some()
            || s.text(ty.node).contains('#')
        {
            return None;
        }
        let mut fields = vec![];
        for &field in s.node(s.role(ty.node, "fields")?).children.iter() {
            if s.node(field).kind != "Field"
                || s.node(field).data["using_field"] == true
                || s.role(field, "default").is_some()
                || !s.group(field, "attributes").is_empty()
            {
                return None;
            }
            for &n in s.group(field, "names") {
                self.step(Ref { node: n, ..ty }, d)?;
                if s.text(n) == "_" {
                    return None;
                }
                fields.push((
                    s.text(n).to_string(),
                    Ref {
                        node: s.role(field, "type")?,
                        ..ty
                    },
                ));
            }
        }
        Some(fields)
    }

    pub(super) fn formal_record(
        &mut self,
        ty: Ref,
        st: &mut State,
        root: usize,
        prefix: &str,
        params: &mut Vec<(Ref, Kind, Effect)>,
        paths: &mut Vec<(usize, String)>,
        d: usize,
    ) -> Option<Value> {
        let mut fields = self.field_types(ty, d)?;
        fields.sort_by(|a, b| a.0.cmp(&b.0));
        let mut items = vec![];
        for (key, t) in fields {
            let path = if prefix.is_empty() {
                key.clone()
            } else {
                format!("{prefix}.{key}")
            };
            let kind = self.kind(t)?;
            let value = match kind {
                Kind::Plain => Value::Plain,
                Kind::Buffer | Kind::Rows => {
                    let v = st.new_object(Some(params.len()));
                    if kind == Kind::Rows {
                        st.objects[v.id].rows = Some(Rows::Full)
                    }
                    params.push((params[root].0, kind, Effect::default()));
                    paths.push((root, path));
                    Value::Buffer(v)
                }
                Kind::Record(child) => {
                    self.formal_record(child, st, root, &path, params, paths, d + 1)?
                }
                _ => return None,
            };
            items.push((key, value));
        }
        Some(st.pack(Some(ty), items))
    }

    pub(super) fn literal_record(
        &mut self,
        x: Ref,
        ty: Ref,
        st: &mut State,
        d: usize,
    ) -> Option<Value> {
        let fields = self.field_types(ty, d)?;
        let s = &self.r.sources[x.file];
        let mut items = vec![];
        let mut used = HashSet::new();
        let elems = s.group(x.node, "elems");
        if elems.len() != fields.len() {
            self.gap = Some((x, "Initialize every field of a checked record explicitly."));
            return None;
        }
        for (i, &e) in elems.iter().enumerate() {
            let (key, t, rhs) = if s.node(e).kind == "FieldValue" {
                let name = s.text(s.role(e, "field")?);
                let field = fields.iter().find(|(k, _)| k == name)?;
                (field.0.clone(), field.1, s.role(e, "value")?)
            } else {
                (fields[i].0.clone(), fields[i].1, e)
            };
            if !used.insert(key.clone()) {
                return None;
            }
            let value = self.expr(Ref { node: rhs, ..x }, st, d + 1)?;
            if self.dynamic_type(t) {
                let Value::Buffer(v) = value else { return None };
                if !v.whole
                    || !st.objects[v.id].dynamic
                    || !matches!(s.node(rhs).kind.as_str(), "Call" | "OrPanic")
                {
                    self.gap=Some((x,"Initialize a dynamic array field with a fresh allocation instead of copying a header."));
                    return None;
                }
                st.objects[v.id].obligation.get_or_insert(x);
                items.push((key, value));
                continue;
            }
            if matches!(value,Value::Pack(i) if st.packs[i].dynamic)
                && s.node(rhs).kind != "Compound"
            {
                return None;
            }
            match (self.kind(t)?, value) {
                (Kind::Plain, v) if v.scalar() => (),
                (Kind::Record(t), Value::Pack(i)) if st.packs[i].ty == Some(t) => (),
                (Kind::Buffer | Kind::Rows, Value::Buffer(v))
                    if !st.objects[v.id].dynamic && st.objects[v.id].place.is_none() =>
                {
                    if v.whole && st.objects[v.id].param.is_none() {
                        st.objects[v.id].obligation.get_or_insert(x);
                    }
                }
                _ => return None,
            }
            items.push((key, value))
        }
        Some(st.pack(Some(ty), items))
    }

    pub(super) fn selected(&mut self, x: Ref, st: &mut State, d: usize) -> Option<Value> {
        let s = &self.r.sources[x.file];
        let base = self.expr(
            Ref {
                node: s.role(x.node, "expr")?,
                ..x
            },
            st,
            d + 1,
        )?;
        let v = st.field(base, s.text(s.role(x.node, "field")?))?;
        if let Value::Buffer(b) = v {
            if st.access(b, false, false).is_none() {
                self.gap=Some((x,"This field needs a live owner. An earlier move, release or conflicting borrow invalidated the field and its aliases."));
                return None;
            }
        }
        Some(v)
    }

    pub(super) fn set_field(
        &mut self,
        x: Ref,
        st: &mut State,
        value: Value,
        d: usize,
    ) -> Option<()> {
        let s = &self.r.sources[x.file];
        let mut node = x.node;
        let mut path = vec![];
        while s.node(node).kind == "Selector" {
            self.step(Ref { node, ..x }, d + path.len())?;
            path.push(s.text(s.role(node, "field")?));
            node = s.role(node, "expr")?;
        }
        if s.node(node).kind != "Ident" {
            return None;
        }
        let root = self.r.symbol(Ref { node, ..x })?;
        let mut old = *st.names.get(&root)?;
        let mut parents = vec![];
        for key in path.into_iter().rev() {
            let Value::Pack(i) = old else { return None };
            let pack = st.packs[i].clone();
            old = st.field(old, key)?;
            parents.push((pack, key));
        }
        match (old, value) {
            (a, b) if a.scalar() && b.scalar() => (),
            (Value::Buffer(a), Value::Buffer(b))
                if a.whole
                    && b.whole
                    && st.objects[a.id].effect.consume
                    && st.objects[a.id].rows.is_none()
                    && st.objects[b.id].rows.is_none()
                    && !st.objects[b.id].dynamic
                    && st.objects[b.id].place.is_none() =>
            {
                st.access(b, false, false)?;
                if st.objects[b.id].param.is_none() {
                    st.objects[b.id].obligation.get_or_insert(x);
                }
            }
            _ => {
                self.gap = Some((
                    x,
                    "Release or transfer the current field before replacing it with a whole owner.",
                ));
                return None;
            }
        }
        let mut next = value;
        for (pack, key) in parents.into_iter().rev() {
            let mut items = pack.items.clone();
            items.iter_mut().find(|(k, _)| k == key)?.1 = next;
            next = st.pack(pack.ty, items);
        }
        st.names.insert(root, next);
        Some(())
    }

    pub(super) fn generic_buffer(&self, ty: Ref) -> bool {
        let s = &self.r.sources[ty.file];
        let Some(el) = s.role(ty.node, "elem") else {
            return false;
        };
        if s.node(el).kind == "PolyType" {
            return s.role(el, "specialization").is_none();
        }
        if s.node(el).kind != "Ident" {
            return false;
        }
        let Some(p) = s
            .ancestors(ty.node)
            .find(|&i| s.node(i).kind == "Procedure")
        else {
            return false;
        };
        let Some(params) = s.role(p, "type").and_then(|sig| s.role(sig, "params")) else {
            return false;
        };
        s.node(params).children.iter().any(|&f| {
            s.role(f, "type").is_some_and(|a| {
                s.node(a).kind == "ArrayType"
                    && s.role(a, "len").is_none()
                    && s.role(a, "elem").is_some_and(|e| {
                        s.node(e).kind == "PolyType"
                            && s.text(e).strip_prefix('$') == Some(s.text(el))
                    })
            })
        })
    }
}

impl Proof<'_, '_, '_> {
    pub(super) fn result_kinds(&self, fields: Ref) -> Option<Vec<Kind>> {
        let s = &self.r.sources[fields.file];
        let mut kinds = vec![];
        for &f in s.node(fields.node).children.iter() {
            if s.role(f, "default").is_some() || !s.group(f, "attributes").is_empty() {
                return None;
            }
            let kind = self.kind(Ref {
                node: s.role(f, "type")?,
                ..fields
            })?;
            if !matches!(kind, Kind::Buffer | Kind::Plain) {
                return None;
            }
            kinds.extend(std::iter::repeat_n(kind, s.group(f, "names").len().max(1)));
        }
        Some(kinds)
    }
    // Permissions are upper bounds. Consuming an argument and returning
    // ownership are obligations. Never coerce a release into a read.
    pub(super) fn compatible_callback(expected: &Summary, real: &Summary) -> bool {
        let result = match (&expected.output, &real.output) {
            (Output::From(allowed, _), Output::From(actual, _)) => {
                actual.iter().all(|i| allowed.contains(i))
            }
            (a, b) => a == b,
        };
        result
            && expected.params.len() == real.params.len()
            && expected
                .params
                .iter()
                .zip(&real.params)
                .all(|((_, a, want), (_, b, got))| {
                    a == b
                        && want.consume == got.consume
                        && !got.drain
                        && !got.forwarded
                        && got.owner.is_none()
                        && got.when.is_none()
                        && rules::within(got.write, want.write, got.exclusive, want.exclusive)
                })
    }
}
