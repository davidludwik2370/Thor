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
                "StructType" | "ProcedureType" | "Call" => return Some(ty),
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
    // Keep the application, not just the struct definition, as the type
    // witness. Two specializations may have completely different owners.
    fn record_base(&self, ty: Ref) -> Option<Ref> {
        let s = &self.r.sources[ty.file];
        let base = if s.node(ty.node).kind == "Call" {
            self.type_definition(Ref {
                node: s.role(ty.node, "callee")?,
                ..ty
            })?
        } else {
            ty
        };
        (self.r.sources[base.file].node(base.node).kind == "StructType").then_some(base)
    }

    // Slice elements may be copied without creating an untracked alias
    // only if *all* fields are inline values. Bound both depth and fanout,
    // including for cyclic declarations and aliases in unfinished programs.
    pub(super) fn inline_element(&self, t: Ref, d: usize, left: &mut usize) -> Option<()> {
        if d > values::NESTING_LIMIT {
            return None;
        }
        *left = left.checked_sub(1)?;
        if values::number(self.r, t) {
            return Some(());
        }
        let s = &self.r.sources[t.file];
        if s.node(t.node).kind == "ArrayType"
            && s.node(t.node).op.is_empty()
            && s.role(t.node, "len").is_some()
        {
            return self.inline_element(
                Ref {
                    node: s.role(t.node, "elem")?,
                    ..t
                },
                d + 1,
                left,
            );
        }
        let record = self.type_definition(t)?;
        let s = &self.r.sources[record.file];
        if s.node(record.node).kind != "StructType"
            || s.role(record.node, "params").is_some()
            || s.text(record.node).contains('#')
        {
            return None;
        }
        for &field in &s.node(s.role(record.node, "fields")?).children {
            if s.node(field).kind != "Field"
                || s.role(field, "default").is_some()
                || !s.group(field, "attributes").is_empty()
            {
                return None;
            }
            self.inline_element(
                Ref {
                    node: s.role(field, "type")?,
                    ..record
                },
                d + 1,
                left,
            )?;
        }
        Some(())
    }

    pub(super) fn same_record(&self, a: Ref, b: Ref) -> bool {
        if a == b {
            return true;
        }
        // Odin checks nominal type identity. Additionally require matching
        // ownership shapes here, including every nested type argument.
        let mut work = vec![(a, b, 0)];
        let mut remaining = values::NESTING_LIMIT;
        while let Some((left, right, depth)) = work.pop() {
            if left == right {
                continue;
            }
            if depth >= values::NESTING_LIMIT || remaining == 0 {
                return false;
            }
            remaining -= 1;
            if self.record_base(left).is_none() || self.record_base(left) != self.record_base(right)
            {
                return false;
            }
            let args = |t: Ref| self.r.sources[t.file].group(t.node, "args");
            if args(left).len() != args(right).len() || args(left).len() > remaining {
                return false;
            }
            for (&x, &y) in args(left).iter().zip(args(right)) {
                match (
                    self.kind(Ref { node: x, ..left }),
                    self.kind(Ref { node: y, ..right }),
                ) {
                    (Some(Kind::Record(a)), Some(Kind::Record(b))) => work.push((a, b, depth + 1)),
                    (Some(a), Some(b)) if a == b => (),
                    _ => return false,
                }
            }
        }
        true
    }

    pub(super) fn field_types(
        &mut self,
        application: Ref,
        d: usize,
    ) -> Option<Vec<(String, Ref, Option<Kind>)>> {
        self.step(application, d)?;
        let ty = self.record_base(application)?;
        let s = &self.r.sources[ty.file];
        if s.text(ty.node).contains('#') {
            return None;
        }
        let mut bindings = HashMap::new();
        if let Some(ps) = s.role(ty.node, "params") {
            let call = &self.r.sources[application.file];
            let mut args = call.group(application.node, "args").iter();
            for &f in s.node(ps).children.iter() {
                if s.node(s.role(f, "type")?).kind != "TypeidType" || s.role(f, "default").is_some()
                {
                    return None;
                }
                for &name in s.group(f, "names") {
                    self.step(Ref { node: name, ..ty }, d)?;
                    let param = s.text(name).strip_prefix('$')?;
                    let arg = Ref {
                        node: *args.next()?,
                        ..application
                    };
                    if call.node(arg.node).kind == "FieldValue"
                        || bindings.insert(param, arg).is_some()
                    {
                        return None;
                    }
                }
            }
            if args.next().is_some() {
                return None;
            }
        } else if ty != application {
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
                let node = s.role(field, "type")?;
                let field_ty = bindings
                    .get(s.text(node))
                    .copied()
                    .unwrap_or(Ref { node, ..ty });
                // Substitute only the leaf of a real slice (or table) type.
                // A type parameter bound to a pointer or record cannot use
                // the scalar rules, even if a previous specialization could.
                let mut override_kind = None;
                if !bindings.is_empty() && field_ty.file == ty.file && field_ty.node == node {
                    let mut leaf = node;
                    for kind in [Kind::Buffer, Kind::Rows] {
                        if s.node(leaf).kind != "ArrayType"
                            || !s.node(leaf).op.is_empty()
                            || s.role(leaf, "len").is_some()
                        {
                            break;
                        }
                        leaf = s.role(leaf, "elem")?;
                        if let Some(arg) = bindings.get(s.text(leaf)) {
                            if !values::number(self.r, *arg) {
                                return None;
                            }
                            override_kind = Some(kind);
                            break;
                        }
                    }
                }
                fields.push((s.text(n).to_string(), field_ty, override_kind));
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
        for (key, t, specialized) in fields {
            let path = if prefix.is_empty() {
                key.clone()
            } else {
                format!("{prefix}.{key}")
            };
            let kind = specialized.or_else(|| self.kind(t))?;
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
            let (key, t, specialized, rhs) = if s.node(e).kind == "FieldValue" {
                let name = s.text(s.role(e, "field")?);
                let field = fields.iter().find(|(k, _, _)| k == name)?;
                (field.0.clone(), field.1, field.2, s.role(e, "value")?)
            } else {
                (fields[i].0.clone(), fields[i].1, fields[i].2, e)
            };
            if !used.insert(key.clone()) {
                return None;
            }
            let val = Ref { node: rhs, ..x };
            let value = if s.node(rhs).kind == "Compound" && s.role(rhs, "type").is_none() {
                let Kind::Record(child) = self.kind(t)? else {
                    return None;
                };
                self.literal_record(val, child, st, d + 1)?
            } else {
                self.expr(val, st, d + 1)?
            };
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
            match (specialized.or_else(|| self.kind(t))?, value) {
                (Kind::Plain, v) if v.scalar() => (),
                (Kind::Record(t), Value::Pack(i)) if self.same_record(st.packs[i].ty?, t) => (),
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
        let base = if let Value::Snapshot(v, i) = base {
            if st.read(v).is_none() {
                self.gap=Some((x,"A field of this snapshot is no longer live. Read the field before calling free_snapshot."));
                return None;
            }
            Value::Pack(i)
        } else {
            base
        };
        if matches!(base, Value::Plain) {
            let mut node = s.role(x.node, "expr")?;
            while s.node(node).kind == "Selector" {
                node = s.role(node, "expr")?;
            }
            if s.node(node).kind == "Index" {
                return Some(Value::Plain);
            }
        }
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
        if s.node(node).kind == "Index" && value.scalar() {
            let v = self.view(
                Ref {
                    node: s.role(node, "expr")?,
                    ..x
                },
                st,
                d + 1,
            )?;
            self.plain(
                Ref {
                    node: s.role(node, "index")?,
                    ..x
                },
                st,
                d + 1,
            )?;
            if st.objects[v.id].rows.is_some() {
                return None;
            }
            return st.touch(
                v,
                Effect {
                    write: true,
                    read: true,
                    ..Effect::default()
                },
            );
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
                if (st.objects[a.id].vacant_slot() || b.whole && a.whole)
                    && !st.objects[a.id].dynamic
                    && st.objects[a.id].rows.is_none()
                    && st.objects[b.id].rows.is_none()
                    && !st.objects[b.id].dynamic
                    && st.objects[b.id].place.is_none() =>
            {
                st.access(b, false, false)?;
                // A field update replaces a header, never the object itself.
                // Both the displaced and the incoming owner remain independently
                // due on all exits, even after a shallow copy or parallel swap.
                for h in [a,b] {
                    let obj = &mut st.objects[h.id];
                    if h.whole && obj.param.is_none() && !obj.local_array && !obj.vacant_slot() {
                        if h == a && a.id != b.id && !obj.effect.consume {
                            obj.obligation = Some(x);
                        } else {
                            obj.obligation.get_or_insert(x);
                        }
                    }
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
                let params = if s.node(a).kind == "Call" {
                    s.group(a, "args")
                } else {
                    std::slice::from_ref(&a)
                };
                params.iter().any(|&a| {
                    s.node(a).kind == "ArrayType"
                        && s.role(a, "len").is_none()
                        && s.role(a, "elem").is_some_and(|e| {
                            s.node(e).kind == "PolyType"
                                && s.text(e).strip_prefix('$') == Some(s.text(el))
                        })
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
    pub(super) fn bind_callback(
        &mut self,
        interface: Ref,
        x: Ref,
        st: &State,
        d: usize,
    ) -> Option<Value> {
        let s = &self.r.sources[x.file];
        if !matches!(s.node(x.node).kind.as_str(), "Ident" | "Selector") {
            return None;
        }
        let target = if let Some(Value::Callback(p)) =
            self.r.symbol(x).and_then(|k| st.names.get(&k))
        {
            *p
        } else {
            let Some(p) = self
                .shapes
                .procedure(x, d)
                .and_then(|decl| self.procedures.get(&decl))
            else {
                self.gap=Some((x,"Use a known procedure or a checked callback. A nil or unknown target has no ownership contract."));
                return None;
            };
            *p
        };
        let expected = self.summary(interface, d)?;
        let actual = self.summary(target, d)?;
        if !self.compatible_callback(&expected, &actual) {
            self.gap=Some((x,"Callback ownership does not match this binding. Check input permissions and returned origins."));
            return None;
        }
        // Keep the interface at joins. No assumption about which target ran.
        Some(Value::Callback(interface))
    }

    fn result_within(&self, expected: &Output, real: &Output) -> bool {
        match (expected, real) {
            (Output::From(allowed, _), Output::From(actual, _)) => {
                !actual.is_empty() && actual.iter().all(|i| allowed.binary_search(i).is_ok())
            }
            (Output::Record(a, x), Output::Record(b, y)) => {
                self.same_record(*a, *b)
                    && x.len() == y.len()
                    && x.iter()
                        .zip(y)
                        .all(|((i, l), (j, r))| i == j && self.result_within(l, r))
            }
            (Output::Tuple(x), Output::Tuple(y)) => {
                x.len() == y.len() && x.iter().zip(y).all(|(l, r)| self.result_within(l, r))
            }
            _ => expected == real,
        }
    }
    pub(super) fn compatible_callback(&self, expected: &Summary, real: &Summary) -> bool {
        self.result_within(&expected.output,&real.output) && expected.paths==real.paths
            && expected.params.len() == real.params.len()
            && expected
                .params
                .iter()
                .zip(&real.params)
                .all(|((_, a, want), (_, b, got))| {
                    (a == b || matches!((a,b),(Kind::Record(x),Kind::Record(y)) if self.same_record(*x,*y)))
                        && rules::callback(
                            want.consume,
                            got.consume,
                            got.drain || got.forwarded || got.owner.is_some() || got.when.is_some(),
                            rules::within(got.write, want.write, got.exclusive, want.exclusive),
                        )
                })
    }
}
