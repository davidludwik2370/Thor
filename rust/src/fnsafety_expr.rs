use super::*;

#[derive(Clone)]
struct Transfer {
    at: Ref,
    slot: usize,
    pure: bool,
    owners: BTreeMap<Origin, Value>,
    input_state: State,
    opaque_types: BTreeMap<Origin, Type>,
}

fn mark_wildcard_owners(value: &mut Value, call: Ref, whole: &mut Vec<Origin>) {
    for owner in &value.refs {
        if matches!(owner, Origin::Owned(at, _) | Origin::Opaque(at, _, _) if *at == call) {
            value.conditional.insert(owner.clone());
            whole.push(owner.clone());
        }
    }
    if value.refs.is_empty() {
        for field in value.fields.values_mut() { mark_wildcard_owners(field, call, whole); }
        whole.append(&mut value.array_owners);
    }
}

impl Check<'_, '_> {
    pub(super) fn zero(&mut self, typ: &Type, depth: usize) -> Value {
        if depth > 24 {
            return Value {
                unknown: true,
                ..Value::default()
            };
        }
        match typ.storage_shape() {
            Type::BigInteger | Type::BigRational => Value {
                big_empty: true,
                ..Value::default()
            },
            Type::Union(..) => Value {
                fields: BTreeMap::from([("<nil-variant>".into(), Value::default())]),
                ..Value::default()
            },
            Type::Pointer(_) => Value {
                pointer: NIL,
                ..Value::default()
            },
            Type::Array { elem, .. } | Type::Fixed { elem, .. } | Type::Vector { elem, .. } => {
                Value {
                    fields: BTreeMap::from([("[]".into(), self.zero(elem, depth + 1))]),
                    length: match typ.storage_shape() {
                        Type::Array { length: Some(n), .. } => usize::try_from(*n).ok(),
                        _ => None,
                    },
                    ..Value::default()
                }
            }
            Type::Function(..) | Type::Procedure(_) => Value {
                callable: NIL,
                ..Value::default()
            },
            Type::Struct(_) | Type::Record(..) | Type::Anonymous(_) => Value {
                fields: self
                    .r
                    .record_fields(typ)
                    .into_iter()
                    .filter(|(n, _)| n != "_")
                    .map(|(name, typ)| (name, self.zero(&typ, depth + 1)))
                    .collect(),
                ..Value::default()
            },
            _ => Value::default(),
        }
    }
    /// Keep the active member and its provenance together at each typed store,
    /// call and return. Native implicit union injection has no separate AST node.
    pub(super) fn union_value(&mut self, value: &mut Value, dest: &Type, expr: Option<Ref>, at: Ref, frame: &Frame) {
        let Type::Union(..) = dest.storage_shape() else { return };
        let variants = self.r.union_variants(dest.storage_shape());
        let from = expr.map(|e| self.typ(e, frame).defaulted());
        let key = if expr.is_some_and(|e| self.r.native_builtin(e, "nil")) {
            Some("<nil-variant>".to_owned())
        } else {
            from.as_ref().filter(|t| variants.contains(t)).map(variant_key)
        };
        if let Some(key) = key {
            let payload = std::mem::take(value);
            value.fields.insert(key, payload);
        } else if value.unknown || !value.refs.is_empty() || value.fields.is_empty()
            || !value.fields.keys().all(|key| key == "<nil-variant>" || variants.iter().any(|t| &variant_key(t)==key)) {
            self.gap(at, "the selected union variant needs a resolved member type");
            value.unknown = true;
        }
    }
    pub(super) fn input(&mut self, typ: &Type, index: usize, depth: usize) -> Value {
        self.input_path(typ, index, vec![], depth)
    }
    pub(super) fn input_path(
        &mut self,
        typ: &Type,
        index: usize,
        path: Vec<String>,
        depth: usize,
    ) -> Value {
        if depth > 24 {
            return Value {
                unknown: true,
                ..Value::default()
            };
        }
        let facts = self.entry_flags(index, &path);
        match typ.storage_shape() {
            Type::Union(..) => {
                let mut value = Value {
                    fields: BTreeMap::from([("<nil-variant>".into(), Value::default())]),
                    ..Value::default()
                };
                for typ in self.r.union_variants(typ) {
                    let key = variant_key(&typ);
                    let mut path = path.clone();
                    path.push(key.clone());
                    value
                        .fields
                        .insert(key, self.input_path(&typ, index, path, depth + 1));
                }
                value
            }
            Type::Array { elem, .. } | Type::Fixed { elem, .. } | Type::Vector { elem, .. } => {
                let mut path = path;
                path.push("[]".into());
                Value {
                    fields: BTreeMap::from([(
                        "[]".into(),
                        self.input_path(elem, index, path, depth + 1),
                    )]),
                    ..Value::default()
                }
            }
            Type::Function(..) | Type::Procedure(_) => Value {
                callable: facts.map_or(
                    self.entry_defaults.last().copied().unwrap_or(NON_NIL),
                    |(callback, _)| callback,
                ),
                callbacks: BTreeSet::from([Origin::Input(index, path)]),
                ..Value::default()
            },
            Type::Struct(_) | Type::Record(..) | Type::Anonymous(_) => Value {
                fields: self
                    .r
                    .record_fields(typ)
                    .into_iter()
                    .filter(|(n, _)| n != "_")
                    .map(|(name, typ)| {
                        let mut path = path.clone();
                        path.push(name.clone());
                        (name, self.input_path(&typ, index, path, depth + 1))
                    })
                    .collect(),
                ..Value::default()
            },
            _ if self.reference_type(typ, 0) => Value {
                pointer: if matches!(typ.storage_shape(), Type::Pointer(_)) {
                    facts.map_or(
                        self.entry_defaults.last().copied().unwrap_or(NON_NIL),
                        |(_, pointer)| pointer,
                    )
                } else {
                    0
                },
                refs: BTreeSet::from([Origin::Input(index, path.clone())]),
                locations: BTreeSet::from([Location {
                    owner: Origin::Input(index, path),
                    path: if matches!(typ.storage_shape(), Type::Pointer(_)) {
                        vec!["^".into()]
                    } else {
                        vec![]
                    },
                }]),
                ..Value::default()
            },
            _ => Value::default(),
        }
    }
    fn finish_temporaries(&mut self, state: &mut State, frame: &mut Frame, root: Ref) {
        if let Some(owners) = state.temporaries.remove(&root) {
            for owner in owners {
                self.release(
                    state,
                    &Value {
                        refs: BTreeSet::from([owner]),
                        ..Value::default()
                    },
                    root,
                    frame,
                );
            }
        }
    }
    pub(super) fn expr(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        at: Ref,
        depth: usize,
    ) -> Value {
        let value = self.expr_inner(state, frame, at, depth);
        self.finish_temporaries(state, frame, at);
        value
    }
    fn expr_inner(&mut self, state: &mut State, frame: &mut Frame, at: Ref, depth: usize) -> Value {
        if state.stopped {
            return Value::default();
        }
        if !self.step(at, frame, state, depth) {
            return Value {
                unknown: true,
                ..Value::default()
            };
        }
        let kind = self.kind(at).to_string();
        match kind.as_str() {
            "SwitchExpr" | "CompileSwitchExpr" => self
                .switch_values(state, frame, at, depth + 1)
                .into_iter()
                .next()
                .unwrap_or_default(),
            "Interpolation" => self.interpolation_value(state, frame, at, depth + 1),
            "Comprehension" => self.comprehension_value(state, frame, at, depth + 1),
            "Ident" => {
                if self.r.native_builtin(at, "nil") {
                    return Value {
                        callable: NIL,
                        pointer: NIL,
                        ..Value::default()
                    };
                }
                if let Some(projection) = self
                    .r
                    .symbol(at)
                    .and_then(|i| self.r.symbols[i].projection.clone())
                {
                    let owner = self.expr(state, frame, projection.owner, depth + 1);
                    self.valid(
                        state,
                        &Value {
                            refs: owner.refs.clone(),
                            ..Value::default()
                        },
                        at,
                        frame,
                    );
                    if let Some(value) = owner.fields.get(&projection.member) {
                        return value.clone();
                    }
                    self.gap(at, "using projection has no resolved local field state");
                    return Value {
                        unknown: true,
                        ..Value::default()
                    };
                }
                if let Some(locations) = state.aliases.get(&self.symbol(at)).cloned() {
                    self.valid_head(
                        state,
                        &Value {
                            refs: locations.iter().map(|l| l.owner.clone()).collect(),
                            ..Value::default()
                        },
                        at,
                        frame,
                    );
                    let typ = self.typ(at, frame);
                    return self.load_memory(state, &locations, &typ, at);
                }
                let local = Location {
                    owner: Origin::Stack(self.symbol(at)),
                    path: vec!["^".into()],
                };
                if state.heap.contains_key(&local) {
                    let typ = self.typ(at, frame);
                    return self.load_memory(state, &BTreeSet::from([local]), &typ, at);
                }
                if let Some(value) = state.env.get(&self.symbol(at)) {
                    return value.clone();
                }
                let targets = self
                    .r
                    .candidates(at)
                    .into_iter()
                    .filter(|p| self.kind(*p) == "Procedure")
                    .collect::<BTreeSet<_>>();
                if !targets.is_empty() {
                    return Value {
                        targets,
                        callable: NON_NIL,
                        ..Value::default()
                    };
                }
                if let Some(id) = self.r.symbol(at) {
                    // A captured scalar/string constant is independent of the
                    // enclosing procedure's frame. Runtime locals still need a
                    // live binding in this invocation.
                    if self.r.symbols[id].constant {
                        match self.r.constant_value(at, &frame.bindings, None) {
                            Some(Constant::Text(_)) => return Value {
                                refs: BTreeSet::from([Origin::Static]),
                                ..Value::default()
                            },
                            Some(Constant::Integer(_) | Constant::Boolean(_) | Constant::Enum(..)) => {
                                return Value::default();
                            }
                            None => {}
                        }
                    }
                    let symbol = &self.r.symbols[id];
                    let source = &self.r.sources[symbol.reference.file];
                    let name_node = symbol.name_node;
                    // Value parameters of the enclosing specialization are
                    // constants even before a concrete instantiation supplies
                    // their value. Only non-reference scalar types qualify.
                    if symbol.parameter && source.node(symbol.name_node).kind == "PolyType" {
                        if let Some(node) = symbol.annotation {
                            let ty = self.r.specialized_type(Ref {node, ..symbol.reference}, &frame.bindings);
                            if matches!(ty.storage_shape(), Type::Enum(_))
                                || matches!(ty.storage_shape(), Type::Scalar {name,..}
                                    if !matches!(name.as_str(), "rawptr"|"any"|"typeid"|"cstring"|"cstring16"))
                            {
                                return Value::default();
                            }
                        }
                    }
                    if source
                        .ancestors(name_node)
                        .any(|node| source.node(node).kind == "Procedure")
                        && !self.r.denotes_type(at)
                    {
                        self.gap(
                            at,
                            "a local binding has no checked initialized ownership state",
                        );
                        return Value {
                            unknown: true,
                            ..Value::default()
                        };
                    }
                }
                let typ = self.typ(at, frame);
                if self.reference_type(&typ, 0) {
                    Value {
                        refs: BTreeSet::from([Origin::Static]),
                        ..Value::default()
                    }
                } else {
                    Value::default()
                }
            }
            "Literal" => {
                if self.text(at).starts_with(['"', '`']) {
                    Value {
                        refs: BTreeSet::from([Origin::Static]),
                        ..Value::default()
                    }
                } else {
                    Value {
                        big_empty: self.r.constant_value(at, &frame.bindings, None)
                            == Some(Constant::Integer(0)),
                        ..Value::default()
                    }
                }
            }
            "Procedure" => Value {
                targets: BTreeSet::from([at]),
                callable: NON_NIL,
                ..Value::default()
            },
            "Call" => self
                .call(state, frame, at, depth + 1)
                .into_iter()
                .next()
                .unwrap_or_default(),
            "Selector" => {
                let Some(base) = self.role(at, "expr") else {
                    self.gap(at, "selector base is unresolved");
                    return Value::default();
                };
                let value = self.expr(state, frame, base, depth + 1);
                self.valid(
                    state,
                    &Value {
                        refs: value.refs.clone(),
                        ..Value::default()
                    },
                    at,
                    frame,
                );
                let name = self
                    .role(at, "field")
                    .map(|r| self.text(r).to_string())
                    .unwrap_or_default();
                let base_type = self.typ(base, frame);
                if matches!(base_type.storage_shape(), Type::BigInteger | Type::BigRational) && name.starts_with('_') {
                    self.issue(at, None, frame, "Pure code cannot inspect Integer/Rational implementation storage; use numeric operators and public properties.");
                    return Value {unknown: true, ..Value::default()};
                }
                if matches!(base_type.storage_shape(), Type::BigRational)
                    && matches!(name.as_str(), "numerator" | "denominator")
                {
                    return self.fresh(state, at, 0);
                }

                if matches!(base_type.storage_shape(), Type::Pointer(_)) {
                    self.pointer_access(state, &value, at, frame);
                    if let Type::Pointer(inner) = base_type.storage_shape() {
                        if matches!(inner.storage_shape(), Type::BigRational)
                            && matches!(name.as_str(), "numerator" | "denominator")
                        {
                            let locations = self.locations(&value);
                            let number = self.load_memory(state, &locations, inner, at);
                            self.valid(state, &number, at, frame);
                            return self.fresh(state, at, 0);
                        }
                    }
                    let locations = self
                        .locations(&value)
                        .into_iter()
                        .map(|mut l| {
                            l.path.push(name.clone());
                            l
                        })
                        .collect();
                    let typ = self.typ(at, frame);
                    return self.load_memory(state, &locations, &typ, at);
                }
                if let Some(field) = value.fields.get(&name) {
                    return field.clone();
                }
                if let Some(path) = self
                    .r
                    .member_path(&base_type, &name)
                    .filter(|path| path.len() > 1)
                {
                    let mut projected = value.clone();
                    for part in path {
                        if projected.pointer != 0 {
                            self.gap(
                                at,
                                "promoted pointer field needs an explicit dereference proof",
                            );
                            return Value {
                                unknown: true,
                                ..projected
                            };
                        }
                        let Some(field) = projected.fields.get(&part) else {
                            self.gap(at, "promoted field has no tracked storage");
                            return Value {
                                unknown: true,
                                ..projected
                            };
                        };
                        projected = field.clone();
                    }
                    return projected;
                }

                let targets = self
                    .r
                    .candidates(at)
                    .into_iter()
                    .filter(|p| self.kind(*p) == "Procedure")
                    .collect::<BTreeSet<_>>();
                if !targets.is_empty() {
                    return Value {
                        targets,
                        callable: NON_NIL,
                        ..Value::default()
                    };
                }
                let typ = self.typ(at, frame);
                if matches!(base_type.storage_shape(), Type::Soa(_))
                    && value.refs.iter().any(|o| matches!(o, Origin::Input(..)))
                {
                    // December Odin exposes a bounded column. Retain the parent
                    // borrow, so the view cannot be freed, returned or mutated.
                    if matches!(typ.storage_shape(), Type::Slice(_) | Type::Soa(_)) {
                        return Value { refs: value.refs, unknown: value.unknown, ..Value::default() };
                    }
                    self.gap(at,"an SOA column needs a resolved slice extent");
                    return Value {
                        unknown: true,
                        ..value
                    };
                }
                if self.reference_type(&typ, 0) || typ.pure_callable() {
                    self.gap(at, "reference field has no resolved local ownership state");
                    Value {
                        unknown: true,
                        ..value
                    }
                } else {
                    Value::default()
                }
            }
            "TypeAssertion" => {
                let Some(base) = self.role(at, "expr") else {
                    self.gap(at,"type assertion has no resolved subject");
                    return Value::default();
                };
                let union = self.expr(state, frame, base, depth+1);
                self.valid_head(state,&union,base,frame);
                let result = self.typ(at,frame);
                let key = variant_key(&result);
                if union.fields.len()==1 && !union.unknown && !result.is_unknown()
                    && matches!(self.typ(base,frame).storage_shape(), Type::Union(..)) {
                    if let Some(value) = union.fields.get(&key) {return value.clone();}
                }
                self.gap(at, "the selected union variant is unproved; use a type switch or an optional assertion");
                Value{unknown:true,..Value::default()}
            }
            "Index" | "MatrixIndex" | "Slice" | "Deref" => {
                if kind != "Deref" {
                    self.check_bounds(at, frame);
                }
                let Some(base) = self.role(at, "expr") else {
                    self.gap(at, "storage base is unresolved");
                    return Value::default();
                };
                let base_type = self.typ(base, frame);
                self.checked_shape(&base_type, base, 0);
                let result_type = self.typ(at, frame);
                self.checked_shape(&result_type, at, 0);
                let mut value = self.expr(state, frame, base, depth + 1);
                if let Type::Pointer(inner) = base_type.storage_shape() {
                    self.pointer_access(state, &value, at, frame);
                    if kind != "Deref" {
                        if self.r.multipointer(base, 0) != Some(false) {
                            self.gap(at, "unbounded or unresolved pointer indexing has no storage-extent proof");
                        }
                        if matches!(
                            inner.storage_shape(),
                            Type::Slice(_) | Type::Dynamic(_) | Type::String { .. }
                        ) {
                            let locations = self.locations(&value);
                            value = self.load_memory(state, &locations, inner, at);
                        }
                    }
                }
                for role in ["index", "low", "high", "max"] {
                    if let Some(e) = self.role(at, role) {
                        self.expr(state, frame, e, depth + 1);
                    }
                }
                self.valid_head(state, &value, at, frame);
                if kind == "Slice" {
                    if value.refs.is_empty() && matches!(base_type.storage_shape(), Type::Array{..} | Type::Fixed{..} | Type::Vector{..}) {
                        let inline = value;
                        value = self.local_address(state, base, at);
                        if self.kind(base) != "Ident" {
                            // A temporary inline array has no binding in the environment.
                            // Keep its reference-containing cells when taking its slice.
                            if !matches!(self.kind(base), "Compound" | "Call") {
                                self.gap(at, "an inline array view needs a tracked storage location");
                            }
                            self.store_memory(state, frame, &self.locations(&value), &inline, at, true);
                        }
                    }
                    if self.role(at, "low").is_some() || self.role(at, "high").is_some() {
                        value.length = None;
                        value.capacity = None;
                    } else if let Type::Array { length: Some(length), .. } = base_type.storage_shape() {
                        value.length = usize::try_from(*length).ok();
                        value.capacity = value.length;
                    }
                    // A full [:] view is releasable only when it preserves an
                    // allocated owner's address; a rebased view never is.
                    value.view |= self.role(at, "low").is_some_and(|low| {
                        self.r.constant_value(low, &frame.bindings, None)
                            != Some(Constant::Integer(0))
                    });
                    if let Some(low) = self.role(at, "low") {
                        let offset = self.r.constant_value(low, &frame.bindings, None);
                        let key = if let Some(Constant::Integer(i)) = offset {
                            format!("@{i}")
                        } else {
                            "@?".into()
                        };
                        value.locations = self
                            .locations(&value)
                            .into_iter()
                            .map(|mut l| {
                                l.path.push(key.clone());
                                l
                            })
                            .collect();
                    }
                    return value;
                }
                let typ = self.typ(at, frame);
                if !value.refs.is_empty() {
                    let locations = if kind == "Deref" {
                        self.locations(&value)
                    } else {
                        let key = self.index_key(state, self.role(at, "index"), frame);
                        self.indexed(self.locations(&value), &key)
                    };
                    return self.load_memory(state, &locations, &typ, at);
                }
                if kind == "Index" {
                    let key = self.index_key(state, self.role(at, "index"), frame);
                    if let Some((site, slot, mut path)) = value.opaque {
                        path.push(key.clone());
                        return self.owned_shape(state, &typ, site, slot, path, 0);
                    }
                    if key == "[]" {
                        return heap::selected_element(value.fields.values(), state).unwrap_or_default();
                    }
                    if let Some(item) = value.fields.get(&key).or_else(|| value.fields.get("[]")) {
                        return item.clone();
                    }
                }
                if self.reference_type(&typ, 0) || typ.pure_callable() {
                    value
                } else {
                    Value::default()
                }
            }
            "Compound" => {
                let typ = self.typ(at, frame);
                self.checked_shape(&typ, at, 0);
                let fields = self.r.record_fields(&typ);
                let mut value = self.zero(&typ, 0);
                for (i, item) in self.group(at, "elems").into_iter().enumerate() {
                    let (name, expr) = if self.kind(item) == "FieldValue" {
                        (
                            self.argument_name(item).map(|f| self.text(f).to_string()),
                            self.argument_value(item),
                        )
                    } else {
                        (fields.get(i).map(|(name, _)| name.clone()), item)
                    };
                    let mut item = self.expr(state, frame, expr, depth + 1);
                    let field_type = name
                        .as_ref()
                        .and_then(|n| {
                            fields
                                .iter()
                                .find(|(field, _)| field == n)
                                .map(|(_, typ)| typ.clone())
                        })
                        .or_else(|| typ.element().cloned())
                        .unwrap_or(Type::Unknown);
                    self.union_value(&mut item, &field_type, Some(expr), expr, frame);
                    if matches!(
                        field_type.storage_shape(),
                        Type::BigInteger | Type::BigRational
                    ) {
                        self.valid(state, &item, at, frame);
                        if !item.big_empty {
                            item = self.fresh(state, at, i + 1);
                        }
                    }
                    let name = name.unwrap_or_else(|| format!("[{i}]"));
                    if name == "[]" {
                        value.fields.entry(name).or_default().join(&item);
                    } else if name != "_" {
                        value.fields.insert(name, item);
                    }
                }
                if let Type::Array { length: Some(n), .. } = typ.storage_shape() {
                    // A fully initialized inline array has no missing zero
                    // element that a runtime index could select.
                    if usize::try_from(*n).ok() == value.fields.len().checked_sub(1)
                        && value.fields.contains_key("[]")
                        && self.group(at, "elems").iter().all(|e| self.kind(*e) != "FieldValue")
                    {
                        value.fields.remove("[]");
                    }
                }
                if matches!(typ.storage_shape(), Type::Slice(_))
                    && !self.group(at, "elems").is_empty()
                {
                    let owner = Origin::Stack(at);
                    state.life.insert(owner.clone(), LIVE);
                    let location = Location {
                        owner: owner.clone(),
                        path: vec![],
                    };
                    state.heap.insert(location.clone(), value);
                    return Value {
                        length: {
                            let items = self.group(at, "elems");
                            items
                                .iter()
                                .all(|item| self.kind(*item) != "FieldValue")
                                .then_some(items.len())
                        },
                        refs: BTreeSet::from([owner]),
                        locations: BTreeSet::from([location]),
                        ..Value::default()
                    };
                }
                if matches!(
                    typ.storage_shape(),
                    Type::Dynamic(_) | Type::Map { .. } | Type::Set(_)
                ) {
                    let mut owner = self.fresh(state, at, 0);
                    self.initialize_heap(state, &mut owner, &typ, Some(value));
                    return owner;
                }
                value
            }
            "Cast" => {
                let Some(expr) = self.role(at, "expr") else {
                    self.gap(at, "cast operand is unresolved");
                    return Value {
                        unknown: true,
                        ..Value::default()
                    };
                };
                let value = self.expr(state, frame, expr, depth + 1);
                self.valid(state, &value, at, frame);
                let typ = self.typ(at, frame);
                if matches!(typ.storage_shape(), Type::Pointer(_))
                    || matches!(typ.storage_shape(),Type::Scalar{name,..} if name=="rawptr")
                {
                    self.gap(at, "pointer casts have no checked storage provenance");
                    Value {
                        unknown: true,
                        ..value
                    }
                } else if matches!(typ.storage_shape(), Type::BigInteger | Type::BigRational) {
                    self.fresh(state, at, 0)
                } else if typ.is_unknown() {
                    self.gap(at, "cast target is unresolved");
                    Value {
                        unknown: true,
                        ..value
                    }
                } else {
                    value
                }
            }
            "Ternary" | "WhenExpr" => {
                if let Some(condition) = self.role(at, "cond") {
                    if kind != "WhenExpr" {self.expr(state, frame, condition, depth + 1);}
                    if let Some(selected) = self.r.context_condition(condition, &frame.bindings) {
                        if let Some(e) = self.role(at, if selected { "x" } else { "y" }) {
                            return self.expr(state, frame, e, depth + 1);
                        }
                    }
                }
                if kind == "WhenExpr" {
                    frame.uncertain += 1;
                }
                let mut other = state.clone();
                let mut value = self
                    .role(at, "x")
                    .map(|r| self.expr(state, frame, r, depth + 1))
                    .unwrap_or_default();
                if let Some(r) = self.role(at, "y") {
                    let alternative = self.expr(&mut other, frame, r, depth + 1);
                    state.join_values(&other, std::slice::from_mut(&mut value), std::slice::from_ref(&alternative));
                } else {
                    state.join(&other);
                }
                if kind == "WhenExpr" {
                    frame.uncertain -= 1;
                }
                value
            }
            "AutoCast" => {
                let Some(expr) = self.role(at, "expr") else { self.gap(at,"auto_cast operand is unresolved"); return Value::default() };
                let value = self.expr(state,frame,expr,depth+1);
                if matches!(self.typ(expr,frame).storage_shape(), Type::Pointer(_)) {
                    self.gap(at,"auto_cast of a pointer requires a verified pointer conversion");
                }
                value
            }
            "Paren" | "Run" | "Runtime" | "OrPanic" | "FieldValue" => self
                .role(
                    at,
                    if kind == "FieldValue" {
                        "value"
                    } else {
                        "expr"
                    },
                )
                .map(|e| self.expr(state, frame, e, depth + 1))
                .unwrap_or_default(),
            "OrElse" => self.fallback_values(state, frame, at, depth + 1).into_iter().next().unwrap_or_default(),
            "Unary" => {
                let Some(expr) = self.role(at, "expr") else {
                    return Value::default();
                };
                if self.r.sources[at.file].node(at.node).op == "&" {
                    if self.kind(expr) == "Compound" {
                        let value = self.expr(state, frame, expr, depth + 1);
                        let pointer = self.stack_address(state, at, at);
                        self.store_memory(state, frame, &self.locations(&pointer), &value, at, true);
                        return pointer;
                    }
                    let projected = self.kind(expr) == "Index"
                        && self.role(expr, "expr").is_some_and(|base| {
                            matches!(
                                self.typ(base, frame).storage_shape(),
                                Type::Array { .. } | Type::Slice(_) | Type::Dynamic(_)
                            )
                        });
                    if self.kind(expr) == "Ident" || projected {
                        if let Some(locations) =
                            self.target_locations(state, frame, expr, depth + 1)
                        {
                            if !locations.is_empty() {
                                let pointer = Value {
                                    refs: locations.iter().map(|l| l.owner.clone()).collect(),
                                    locations,
                                    pointer: NON_NIL,
                                    view: projected,
                                    ..Value::default()
                                };
                                self.valid_head(state, &pointer, at, frame);
                                return pointer;
                            }
                        }
                    }
                    self.gap(at, "address has no tracked borrow location");
                    Value {
                        unknown: true,
                        ..Value::default()
                    }
                } else {
                    let value = self.expr(state, frame, expr, depth + 1);
                    if self.r.sources[at.file].node(at.node).op == "**" {
                        return value;
                    }
                    self.valid(state, &value, at, frame);
                    if matches!(
                        self.typ(at, frame).storage_shape(),
                        Type::BigInteger | Type::BigRational
                    ) {
                        self.fresh(state, at, 0)
                    } else {
                        Value::default()
                    }
                }
            }
            "Binary" => {
                let op = self.r.sources[at.file].node(at.node).op.clone();
                if op == "++" {
                    // The lowering requires constant array/slice operands.
                    // There are no runtime argument effects or new owners.
                    let typ = self.typ(at, frame);
                    if typ.element().is_none_or(|elem| self.reference_type(elem, 0) || self.contains_callback(elem, 0)) {
                        self.gap(at, "constant concatenation with reference elements needs a storage contract");
                    }
                    return if matches!(typ.storage_shape(), Type::Slice(_)) {
                        Value {refs:BTreeSet::from([Origin::Static]), ..Value::default()}
                    } else {
                        Value::default()
                    };
                }
                if matches!(op.as_str(), "&&" | "||") {
                    if let (Some(left), Some(right)) =
                        (self.role(at, "left"), self.role(at, "right"))
                    {
                        self.expr(state, frame, left, depth + 1);
                        let yes = op == "&&";
                        if self.r.context_condition(left, &frame.bindings) != Some(!yes) {
                            let mut branch = state.clone();
                            if self.refine(&mut branch, left, yes, frame) {
                                self.expr(&mut branch, frame, right, depth + 1);
                                state.join(&branch);
                            }
                        }
                    }
                    return Value::default();
                }
                let mut value = Value::default();
                for role in ["left", "right"] {
                    if let Some(e) = self.role(at, role) {
                        let v = self.expr(state, frame, e, depth + 1);
                        if matches!(op.as_str(), "==" | "!=")
                            && [self.role(at, "left"), self.role(at, "right")]
                                .into_iter()
                                .flatten()
                                .any(|e| self.r.native_builtin(e, "nil"))
                        {
                            frame
                                .callback_conditions
                                .extend(v.callbacks.iter().cloned());
                            if v.pointer != 0 {
                                frame.pointer_conditions.extend(
                                    v.refs
                                        .iter()
                                        .filter(|origin| matches!(origin, Origin::Input(..)))
                                        .cloned(),
                                );
                            }
                        }
                        // Comparing a descriptor/address with nil reads the
                        // already-copied header, not the released payload.
                        let header_only = matches!(op.as_str(), "==" | "!=")
                            && [self.role(at, "left"), self.role(at, "right")]
                                .into_iter()
                                .flatten()
                                .any(|e| self.r.native_builtin(e, "nil"))
                            && matches!(
                                self.typ(e, frame).storage_shape(),
                                Type::Pointer(_)
                                    | Type::Slice(_)
                                    | Type::Dynamic(_)
                                    | Type::Function(..)
                                    | Type::Procedure(_)
                            );
                        if !header_only {
                            self.valid(state, &v, at, frame);
                        }
                        value.join(&v);
                    }
                }
                let typ = self.typ(at, frame);
                if matches!(typ.storage_shape(), Type::BigInteger | Type::BigRational) {
                    self.fresh(state, at, 0)
                } else if typ.is_string() && matches!(op.as_str(), "+" | "*") {
                    // Odin permits string addition at compile time. Thor's
                    // repetition lowering enforces the same operand rule.
                    match self.r.constant_value(at, &frame.bindings, None) {
                        Some(Constant::Text(text)) if text.is_empty() => Value::default(),
                        _ => Value {refs: BTreeSet::from([Origin::Static]), ..Value::default()},
                    }
                } else if self.reference_type(&typ, 0) {
                    self.gap(at, "reference-valued arithmetic needs an ownership model");
                    value.unknown = true;
                    value
                } else {
                    Value::default()
                }
            }
            "Directive" if matches!(self.text(at), "#caller_expression" | "#procedure") => Value {
                refs: BTreeSet::from([Origin::Static]),
                ..Value::default()
            },
            "Directive" if self.text(at) == "#caller_location" => {
                let typ = self.typ(at, frame);
                Value {
                    fields: self
                        .r
                        .record_fields(&typ)
                        .iter()
                        .map(|(name, typ)| {
                            (
                                name.clone(),
                                if typ.is_string() {
                                    Value {
                                        refs: BTreeSet::from([Origin::Static]),
                                        ..Value::default()
                                    }
                                } else {
                                    Value::default()
                                },
                            )
                        })
                        .collect(),
                    ..Value::default()
                }
            }
            "Directive" | "Implicit" | "ImplicitSelector" | "TypeidType" | "PolyType"
            | "ArrayType" | "SliceType" | "DynamicArrayType" | "StructType" | "ProcedureType"
            | "PointerType" | "MapType" | "SetType" => Value::default(),
            "OrReturn" => {
                self.gap(at, "which storage reaches the caller on this or_return exit. Write the status check and early return as separate statements");
                Value { unknown: true, ..Value::default() }
            }
            _ => {
                self.gap(
                    at,
                    &format!("{kind} expressions are outside the initial flow model"),
                );
                Value {
                    unknown: true,
                    ..Value::default()
                }
            }
        }
    }
    fn expanded_values(&mut self, state: &mut State, frame: &mut Frame, at: Ref, operand: Ref, value: &Value) -> Vec<Value> {
        let typ = self.typ(operand, frame);
        self.valid(state, value, at, frame);
        let fields = match typ.storage_shape() {
            record @ (Type::Struct(_) | Type::Record(..) | Type::Anonymous(_)) => self.r.record_fields(record),
            Type::Array { elem, length: Some(n) } if (0..=MAX_FACTS as i128).contains(n) => {
                (0..*n).map(|i| (format!("[{i}]"), *elem.clone())).collect()
            }
            _ => {
                self.gap(at, "value expansion has no resolved bounded record/array shape");
                return vec![];
            }
        };
        fields.into_iter().map(|(name, field_type)| {
            if name == "_" && (self.reference_type(&field_type, 0) || self.contains_callback(&field_type, 0)) {
                self.gap(at, "expanded padding exposes reference or callable storage forbidden in Pure code");
            }
            if let Some(field) = value.fields.get(&name).or_else(|| value.fields.get("[]")) {
                return field.clone();
            }
            if let Some((site, slot, mut path)) = value.opaque.clone() {
                path.push(name);
                return self.owned_shape(state, &field_type, site, slot, path, 0);
            }
            if self.reference_type(&field_type, 0) || self.contains_callback(&field_type, 0) {
                self.gap(at, "an expanded reference field has no tracked storage");
            }
            self.zero(&field_type, 0)
        }).collect()
    }

    pub(super) fn values(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        expr: Ref,
        depth: usize,
    ) -> Vec<Value> {
        let values = if self.kind(expr) == "Paren" {
            if !self.step(expr, frame, state, depth) { return vec![]; }
            let Some(inner) = self.role(expr, "expr") else { return vec![]; };
            self.values(state, frame, inner, depth + 1)
        } else if self.kind(expr) == "Unary" && self.r.sources[expr.file].node(expr.node).op == "**" {
            if !self.step(expr, frame, state, depth) { return vec![]; }
            let Some(operand) = self.role(expr, "expr") else {
                self.gap(expr, "value expansion needs one resolved operand");
                return vec![];
            };
            let value = self.expr(state, frame, operand, depth + 1);
            self.expanded_values(state, frame, expr, operand, &value)
        } else if matches!(self.kind(expr), "SwitchExpr" | "CompileSwitchExpr") {
            self.switch_values(state, frame, expr, depth + 1)
        } else if self.kind(expr) == "OrElse" {
            self.fallback_values(state, frame, expr, depth + 1)
        } else if self.kind(expr) == "Call" {
            self.call(state, frame, expr, depth + 1)
        } else {
            vec![self.expr(state, frame, expr, depth + 1)]
        };
        self.finish_temporaries(state, frame, expr);
        values
    }
    fn fallback_values(&mut self, state: &mut State, frame: &mut Frame, at: Ref, depth: usize) -> Vec<Value> {
        if !self.step(at, frame, state, depth) { return vec![]; }
        let (Some(left), Some(right)) = (self.role(at,"x"), self.role(at,"y")) else {
            self.gap(at,"fallback operands are unresolved");
            return vec![];
        };
        let mut success = if self.kind(left) == "TypeAssertion" {
            let Some(base) = self.role(left, "expr") else {
                self.gap(left, "optional type assertion has no resolved union operand");
                return vec![];
            };
            let union = self.expr(state, frame, base, depth + 1);
            self.valid_head(state, &union, base, frame);
            let base_type = self.typ(base, frame);
            let result_type = self.typ(left, frame);
            if !matches!(base_type.storage_shape(), Type::Union(..)) || result_type.is_unknown()
                || union.opaque.is_some() || !union.fields.keys().any(|k| k.starts_with("<variant:") || k == "<nil-variant>") {
                self.gap(left, "optional type assertion needs a resolved tagged union value");
            }
            // The optional form tests the tag before accessing the payload,
            // even in an unchecked build. Retain the selected member's owner.
            let value = union.fields.get(&variant_key(&result_type)).cloned()
                .unwrap_or_else(|| self.zero(&result_type, 0));
            self.finish_temporaries(state, frame, left);
            vec![value]
        } else {
            self.values(state, frame, left, depth + 1)
        };
        if state.stopped { return success; }
        // Native optional expressions such as an index can expose the status
        // implicitly. An ordinary multi-result call carries it explicitly.
        if success.len() > 1 { success.pop(); }
        let mut fallback = state.clone();
        let defaults = if self.kind(right) == "FallbackList" {
            self.group(right,"args").into_iter().map(|item| {
                if self.text(item) == "_" { Value::default() }
                else { self.expr(&mut fallback, frame, item, depth + 1) }
            }).collect()
        } else { self.values(&mut fallback, frame, right, depth + 1) };
        if !fallback.stopped {
            if success.len() != defaults.len() {
                self.gap(at,"fallback result storage shapes do not match");
            }
            state.join_values(&fallback, &mut success, &defaults);
        }
        success
    }
    fn call(&mut self, state: &mut State, frame: &mut Frame, at: Ref, depth: usize) -> Vec<Value> {
        if !self.step(at, frame, state, depth) {
            return vec![Value {
                unknown: true,
                ..Value::default()
            }];
        }
        let Some(callee) = self.role(at, "callee") else {
            return vec![];
        };
        if self.kind(callee) == "Directive" && self.text(callee) == "#assert" {
            // Odin requires a constant condition. It generates no runtime call.
            return vec![];
        }
        if self.text(callee) == "#caller_expression" {
            return vec![Value {
                refs: BTreeSet::from([Origin::Static]),
                ..Value::default()
            }];
        }
        let builtin = crate::purity::builtin_call(self.r, at).or_else(|| {
            crate::borroweval::Evaluator {
                resolver: self.r,
                arena: &mut crate::borrowflow::Arena::default(),
            }
            .builtin(at)
            .filter(|name| {
                [
                    "new",
                    "new_clone",
                    "clone",
                    "free",
                    "resize",
                    "reserve",
                    "unreachable",
                    "typeid_of",
                ]
                .contains(&name.as_str())
            })
        });
        if builtin.as_deref() == Some("assert")
            && self.r.flags.iter().any(|f| f == "-disable-assert")
        {
            return vec![];
        }
        if matches!(
            builtin.as_deref(),
            Some("size_of" | "align_of" | "type_of" | "typeid_of" | "offset_of")
        ) {
            return vec![Value::default()];
        }
        let args = self.group(at, "args");
        if matches!(builtin.as_deref(), Some("len" | "cap")) {
            if let [arg] = args.as_slice() {
                let typ = self.typ(*arg, frame);
                let shape = match typ.storage_shape() {
                    Type::Pointer(elem) => elem.storage_shape(),
                    other => other,
                };
                // Odin folds these queries from the type. Their operand,
                // including any local writes in a helper call, never runs.
                if matches!(shape, Type::Array { .. } | Type::Vector { .. })
                    || matches!(shape, Type::Fixed { .. }) && builtin.as_deref() == Some("cap")
                    || self.r.denotes_type(*arg)
                {
                    return vec![Value::default()];
                }
                if shape.is_unknown() {
                    self.gap(at, "whether the length or capacity operand is evaluated depends on an unresolved type");
                }
            }
        }
        let dynamic_delete = builtin.as_deref() == Some("delete") && args.first().is_some_and(|arg|
            self.argument_name(*arg).is_none() && matches!(self.typ(*arg, frame).storage_shape(), Type::Dynamic(_)));
        let parallel = crate::parallelcompile::is_call(self.r, at);
        let intrinsic = crate::purity::deterministic_intrinsic(self.r, callee);
        let library = ["core:slice", "core:strings", "thor:big", "thor:pure"]
            .into_iter()
            .find_map(|lib| {
                crate::evaluation::library_member(self.r, callee, lib)
                    .filter(|name| {
                        name == "clone" && crate::privileges::verified_library(self.r, callee, lib)
                    })
                    .map(|name| (lib, name))
            });
        // Native calls evaluate and capture their target before evaluating arguments.
        // An argument can overwrite a callback cell or release its containing storage.
        let constructor = builtin.is_none() && self.r.denotes_type(callee);
        let ordinary = builtin.is_none() && library.is_none() && !parallel && intrinsic.is_none() && !constructor;
        let callable = ordinary.then(|| self.expr(state, frame, callee, depth + 1));
        let mut arguments = BTreeMap::new();
        let mut inputs = Vec::new();
        for (slot, arg) in args.iter().enumerate() {
            let actual = self.argument_value(*arg);
            let source_location = builtin.as_deref() == Some("delete") && (
                self.argument_name(*arg).is_some_and(|label| self.text(label) == "loc")
                || dynamic_delete && slot == 1 && self.argument_name(*arg).is_none());
            // An untyped empty location literal is initialized by the native
            // delete overload. Every nonempty argument still evaluates normally.
            let value = if source_location && self.kind(actual) == "Compound"
                && self.role(actual, "type").is_none() && self.group(actual, "elems").is_empty()
                && self.r.sources[actual.file].node(actual.node).children.is_empty() {
                Value::default()
            } else { self.expr(state, frame, *arg, depth + 1) };
            arguments.insert(self.argument_value(*arg), value.clone());
            inputs.push(value);
        }
        if parallel {
            return self.pmap_values(state, frame, at, &args, &inputs, depth + 1);
        }
        if let Some(intrinsic) = intrinsic {
            for input in &inputs {
                self.valid(state, input, at, frame);
            }
            let typ = self.typ(at, frame);
            if !(intrinsic.starts_with("type_") || !self.reference_type(&typ, 0)) {
                self.gap(
                    at,
                    "intrinsic result has no checked reference-storage contract",
                );
            }
            let count = self
                .r
                .signature(callee)
                .map(|sig| self.r.fields(sig, "results").len())
                .unwrap_or(1);
            return vec![Value::default(); count];
        }
        if library.as_ref().is_some_and(|(lib, _)| *lib == "thor:pure") {
            if args.len() != 1 || self.argument_name(args[0]).is_some_and(|field| self.text(field) != "value") {
                self.gap(at, "an explicit deep-clone allocator has no checked contract");
                return vec![];
            }
            let data = self.snapshot(state, &inputs[0], at, &mut BTreeSet::new(), 0);
            self.valid(state, &data, at, frame);
            let argument = self.argument_value(args[0]);
            let typ = self.typ(argument, frame);
            self.checked_shape(&typ, at, 0);
            if state.exact_range && matches!(typ.storage_shape(), Type::String { .. }) {
                // A flat cloned string has a single independent backing owner.
                return vec![self.fresh(state, at, 0)];
            }
            if !state.opaque_calls.insert(at) && self.reference_type(&typ, 0) {
                self.gap(at, "repeated deep-clone result needs generation tracking");
            }
            return vec![self.owned_shape(state, &typ, at, 0, vec![], 0)];
        }
        let name = builtin
            .as_deref()
            .or_else(|| library.as_ref().map(|(_, name)| name.as_str()))
            .unwrap_or("");
        if name == "append" {
            let ellipsis = self.r.sources[at.file].node(at.node).spans.get("ellipsis");
            let pack = args.iter().position(|arg| {
                self.argument_name(*arg).is_some_and(|n| self.text(n) == "args")
                    || ellipsis.is_some_and(|span| self.r.sources[arg.file].node(arg.node).span.start >= span.end)
            });
            let result = self.fixed_sequence_call(state, frame, at, name, &args, &inputs).unwrap_or_else(|| {
                let (ordered, values) = self.contract_arguments(at, name, &args, &inputs);
                self.grow(state, frame, at, name, &ordered, &values, pack.is_some());
                vec![Value::default(), Value::default()]
            });
            if let Some(i) = pack {
                if let Some(site) = self.copied_sequence_site(self.argument_value(args[i]), &inputs[i], frame) {
                    Self::finish_sequence_copy(state, site, &inputs[i]);
                }
            }
            return result;
        }
        if matches!(
            name,
            "clear" | "pop" | "pop_safe" | "pop_front" | "pop_front_safe"
        ) {
            if let Some(values) = self.fixed_sequence_call(state, frame, at, name, &args, &inputs) {
                return values;
            }
        }
        let (contract_args, contract_inputs) = self.contract_arguments(at, name, &args, &inputs);
        let original_args = args;
        let original_inputs = inputs;
        let args = contract_args;
        let inputs = contract_inputs;
        if matches!(
            name,
            "make" | "new" | "new_clone" | "clone" | "free" | "delete"
        ) {
            let positional = original_args
                .iter()
                .filter(|a| self.kind(**a) != "FieldValue")
                .count();
            let limit = if name == "make" {
                if matches!(self.typ(at, frame).storage_shape(), Type::Dynamic(_)) {
                    3
                } else {
                    2
                }
            } else if dynamic_delete {
                2 // The second positional parameter is a source location.
            } else {
                1
            };
            if positional > limit
                || original_args.iter().any(|arg| {
                    self.argument_name(*arg)
                        .is_some_and(|field| self.text(field) == "allocator")
                })
            {
                self.gap(at, "an explicit allocator has no fn safety contract");
            }
        }
        match name {
            "panic" | "unreachable" => {
                // Reporting a panic still reads its arguments. Termination
                // cannot justify handing the runtime a dangling message.
                for input in &inputs {
                    let data = self.snapshot(state, input, at, &mut BTreeSet::new(), 0);
                    self.valid(state, &data, at, frame);
                }
                state.stopped = true;
                return vec![];
            }
            "len" | "cap" | "size_of" | "align_of" | "type_of" | "typeid_of" | "offset_of" => {
                for (arg, value) in args.iter().zip(&inputs) {
                    if matches!(self.typ(*arg, frame).storage_shape(), Type::Pointer(_))
                    {
                        self.pointer_access(state, value, at, frame);
                    }
                }
                return vec![Value::default()];
            }
            "make" | "new" | "new_clone" | "clone" => {
                for input in &inputs {
                    self.valid(state, input, at, frame);
                }
                // The reviewed default slice constructor has no backing
                // allocation for a literal zero length. Repeated nil cleanup
                // must not be mistaken for a double free.
                if name == "make" && args.len() == 2 {
                    let typ = self.typ(at, frame);
                    if matches!(typ.storage_shape(), Type::Slice(_))
                        && self.r.constant_value(
                            self.argument_value(args[1]),
                            &frame.bindings,
                            None,
                        ) == Some(Constant::Integer(0))
                    {
                        return vec![Value::default()];
                    }
                }
                let mut value = self.fresh(state, at, 0);
                let typ = self.typ(at, frame);
                self.checked_shape(&typ, at, 0);
                let initial = if name == "clone" {
                    inputs.first().map(|input| {
                        let mut data = self.snapshot(state, input, at, &mut BTreeSet::new(), 0);
                        if let Type::Slice(elem) | Type::Dynamic(elem) = typ.storage_shape() {
                            let locations = self.indexed(self.locations(input), "[]");
                            let item = self.load_memory(state, &locations, elem, at);
                            data.fields.entry("[]".into()).or_insert(item);
                        }
                        data
                    })
                } else if name == "new_clone" {
                    inputs.first().cloned()
                } else {
                    None
                };
                self.initialize_heap(state, &mut value, &typ, initial);
                if matches!(typ.storage_shape(), Type::Dynamic(_)) {
                    value.length = args.get(1).and_then(|arg| self.constant_size(*arg, frame));
                    value.capacity = args
                        .get(2)
                        .and_then(|arg| self.constant_size(*arg, frame))
                        .or(value.length);
                }
                return vec![value];
            }
            "delete" | "free" => {
                if let Some(value) = inputs.first() {
                    self.release(state, value, at, frame);
                    if let Some(arg) = args.first() {
                        let arg = self.argument_value(*arg);
                        if matches!(
                            self.typ(arg, frame).storage_shape(),
                            Type::BigInteger | Type::BigRational
                        ) {
                            let typ = self.typ(arg, frame);
                            let zero = self.zero(&typ, 0);
                            self.assign(state, frame, arg, zero, depth + 1);
                        }
                    }
                }
                return vec![];
            }
            "complex" | "quaternion" | "real" | "imag" | "jmag" | "kmag" | "conj" => {
                // These native arithmetic operations read their operands and
                // return scalar values. Operand evaluation can still have effects.
                for input in &inputs {
                    self.valid(state, input, at, frame);
                }
                return vec![Value::default()];
            }
            "assert" | "min" | "max" | "abs" | "clamp" => {
                if matches!(name, "min" | "max") {
                    if let Some(plan) = crate::extremaplan::plan(self.r, at) {
                        let mut selected = None::<Value>;
                        for ((part, node), input) in plan.parts.iter().zip(&inputs) {
                            self.valid(state, input, at, frame);
                            if matches!(part, crate::extremaplan::Part::Scalar) {
                                if let Some(previous) = &mut selected {previous.join_alternatives(input, &state.life, &state.life);} else {selected = Some(input.clone());}
                                continue;
                            }
                            let typ = self.typ(Ref {node: *node, ..at}, frame);
                            let Some(element) = typ.storage_shape().element() else {
                                self.gap(at, "spread comparison needs a resolved element type");
                                continue;
                            };
                            if self.reference_type(element, 0) {
                                // An inline array and a slice store their element
                                // identities in the value and in its backing cells respectively.
                                let item = if matches!(typ.storage_shape(), Type::Array{..}) {
                                    if input.opaque.is_some() {
                                        self.gap(at, "comparison of opaque array elements needs an element-storage proof");
                                    }
                                    heap::selected_element(input.fields.values(), state).unwrap_or_default()
                                } else {
                                    let locations = self.indexed(self.locations(input), "[]");
                                    self.load_memory(state, &locations, element, at)
                                };
                                self.valid(state, &item, at, frame);
                                if let Some(previous) = &mut selected {previous.join_alternatives(&item, &state.life, &state.life);} else {selected = Some(item); }
                            }
                        }
                        let typ = self.typ(at, frame);
                        let mut results = vec![if self.reference_type(&typ, 0) {selected.unwrap_or_default()} else {Value::default()}];
                        if plan.optional { results.push(Value::default()); }
                        return results;
                    }
                }
                for input in &inputs {
                    self.valid(state, input, at, frame);
                }
                let typ = self.typ(at, frame);
                return vec![if self.reference_type(&typ, 0) {
                    inputs.into_iter().reduce(|mut a, b| {
                        a.join_alternatives(&b, &state.life, &state.life);
                        a
                    }).unwrap_or_default()
                } else {
                    Value::default()
                }];
            }
            "expand_values" => {
                if let ([arg], [value]) = (args.as_slice(), inputs.as_slice()) {
                    return self.expanded_values(state, frame, at, *arg, value);
                }
                self.gap(at, "value expansion needs one resolved operand");
                return vec![];
            }
            "copy" => {
                for input in &inputs {
                    self.valid_head(state, input, at, frame);
                }
                if let ([dst, src], [destination, source]) = (args.as_slice(), inputs.as_slice()) {
                    if destination.length == Some(0) || source.length == Some(0) {
                        return vec![Value::default()];
                    }
                    let destination_type = self.typ(*dst, frame);
                    let source_type = self.typ(*src, frame);
                    let item = match (destination_type.storage_shape(), source_type.storage_shape()) {
                        (Type::Slice(elem), Type::Slice(_)) => {
                            if self.reference_type(elem, 0) || self.contains_callback(elem, 0) {
                                // copy is shallow. Snapshot all possible source cells before
                                // updating the destination, including when ranges overlap.
                                let from = self.indexed(self.locations(source), "[]");
                                self.load_memory(state, &from, elem, at)
                            } else { Value::default() }
                        }
                        (Type::Slice(elem), Type::String { .. }) if !self.reference_type(elem, 0) => Value::default(),
                        _ => {
                            self.gap(at, "bulk copy needs resolved slice element types");
                            return vec![Value::default()];
                        }
                    };
                    // Scalar copies also write. Carry that fact through helper
                    // summaries so their callers can check the backing owner.
                    let to = self.indexed(self.locations(destination), "[]");
                    self.store_memory(state, frame, &to, &item, at, false);
                } else {
                    self.gap(at, "bulk copy needs a resolved source and destination");
                }
                return vec![Value::default()];
            }
            "resize" | "reserve" => {
                self.grow(state, frame, at, name, &args, &inputs, false);
                return vec![Value::default(), Value::default()];
            }
            _ => {}
        }
        // Only the reviewed primitive contracts above rearrange arguments.
        // Ordinary call plans retain the original expressions and order.
        let args = original_args;
        let inputs = original_inputs;
        if constructor {
            let typ = self.typ(at, frame);
            if matches!(typ.storage_shape(), Type::BigInteger | Type::BigRational) {
                for input in &inputs {
                    self.valid(state, input, at, frame);
                }
                return vec![if inputs.first().is_some_and(|v| v.big_empty) {
                    Value {
                        big_empty: true,
                        ..Value::default()
                    }
                } else {
                    self.fresh(state, at, 0)
                }];
            }
            if matches!(typ.storage_shape(), Type::Union(..)) {
                let mut value = inputs.into_iter().next().unwrap_or_default();
                self.union_value(&mut value, &typ, args.first().copied(), at, frame);
                return vec![value];
            }
            return vec![inputs.into_iter().next().unwrap_or_default()];
        }
        let callable = callable.unwrap_or_else(|| self.expr(state, frame, callee, depth + 1));
        if !callable.callable_guarded {
            frame.invoked_callbacks.extend(callable.callbacks.iter().cloned());
        }
        if callable.callable == NIL && callable.callbacks.is_empty() {
            self.issue(at, None, frame, "callback is nil at this call; initialize it or guard it against nil");
        } else if callable.callable & NIL != 0
            || (!callable.callbacks.is_empty() && !callable.callable_guarded)
        {
            // Ordinary helper summaries initially assume non-null inputs. An
            // incoming callback is still a runtime value in its checked body.
            self.callback_guards.entry(callee.file).or_default().insert(callee.node);
        }
        // A branch may select either a named function or a caller-supplied one.
        // Only the declared callback contract is common to every such target.
        let runtime_target = callable.opaque_callable || !callable.callbacks.is_empty();
        let mut plans = Vec::new();
        if !runtime_target {
            if !callable.targets.is_empty() && self.typ(callee, frame).storage_shape().signature().is_some() {
                // A value has already selected one of these bodies at runtime.
                // Ranking them together as overloads can drop a generic body
                // when another branch stores a concrete one.
                if callable.targets.len() > 8 {
                    self.gap(at, "more than eight callback alternatives");
                    return vec![Value { unknown: true, ..Value::default() }];
                }
                for target in &callable.targets {
                    plans.extend(self.r.call_plans_for_targets(at, &frame.bindings, std::slice::from_ref(target)));
                }
                plans.retain(|plan| self.kind(plan.procedure) == "Procedure");
                if plans.len() != callable.targets.len() {
                    // A partial set cannot justify narrower effects. Fall back
                    // to the declared callback contract and check every input.
                    plans.clear();
                }
            } else {
                plans = self.r.call_plans(at, &frame.bindings);
                plans.retain(|plan| self.kind(plan.procedure) == "Procedure");
            }
        }
        if !plans.is_empty() && plans.iter().all(|p| crate::purity::io_target(self.r, p.procedure)) {
            self.issue(at, None, frame, &format!("pure code cannot call '{}' because it performs I/O", self.text(callee)));
            return vec![];
        }
        if !plans.is_empty()
            && plans
                .iter()
                .all(|p| crate::purity::llvm_primitive(self.r, p.procedure))
        {
            for input in &inputs {
                self.valid(state, input, at, frame);
            }
            let count = self.r.fields(plans[0].signature, "results").len();
            return vec![Value::default(); count];
        }
        let mut output: Vec<Value> = vec![];
        if !plans.is_empty() {
            let original = state.clone();
            let mut joined: Option<State> = None;
            if plans.len() > 8 {
                self.gap(at, "more than eight callback alternatives");
                return vec![Value {
                    unknown: true,
                    ..Value::default()
                }];
            }
            for plan in plans {
                let mut branch = original.clone();
                let mut actuals = vec![];
                let params = self.r.fields(plan.signature, "params");
                let variadics = self
                    .role(plan.procedure, "type")
                    .and_then(|signature| self.role(signature, "params"))
                    .map(|params| {
                        self.r.sources[params.file]
                            .node(params.node)
                            .children
                            .iter()
                            .flat_map(|field| {
                                let field = Ref {
                                    node: *field,
                                    ..params
                                };
                                let variadic = self.r.sources[field.file].node(field.node).data
                                    ["variadic"]
                                    == true;
                                std::iter::repeat_n(variadic, self.group(field, "names").len())
                            })
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_default();
                for (i, actual) in plan.arguments.iter().enumerate() {
                    let mut value = Value::default();
                    let packed = actual.first().is_some_and(|arg| {
                        self.r.sources[at.file]
                            .node(at.node)
                            .spans
                            .get("ellipsis")
                            .is_some_and(|span| {
                                self.r.sources[arg.file].node(arg.node).span.start >= span.end
                            })
                            || self.group(at, "args").iter().any(|node| {
                                self.kind(*node) == "FieldValue"
                                    && self.role(*node, "value") == Some(*arg)
                            })
                    });
                    let pack = variadics.get(i) == Some(&true) && !packed;
                    for (j, actual) in actual.iter().enumerate() {
                        let mut v = arguments
                            .get(actual)
                            .cloned()
                            .unwrap_or_else(|| self.expr(&mut branch, frame, *actual, depth + 1));
                        if let Some(t) = params.get(i).and_then(|(_,t)| *t) {
                            let typ = self.r.specialized_type(t, &plan.bindings);
                            let dest = if pack {typ.element().unwrap_or(&typ)} else {&typ};
                            self.union_value(&mut v, dest, Some(*actual), at, frame);
                        }
                        if pack {
                            value.fields.insert(format!("[{j}]"), v);
                        } else if j == 0 {
                            value = v;
                        } else {
                            value.join(&v);
                        }
                    }
                    if pack && !actual.is_empty() {
                        let owner = Origin::Stack(at);
                        branch.life.insert(owner.clone(), LIVE);
                        let location = Location {
                            owner: owner.clone(),
                            path: vec![],
                        };
                        branch.heap.insert(location.clone(), value);
                        value = Value {
                            refs: BTreeSet::from([owner]),
                            locations: BTreeSet::from([location]),
                            ..Value::default()
                        };
                    }
                    actuals.push(value);
                }
                let mut branch_output = vec![];
                self.apply_callee(
                    &mut branch,
                    frame,
                    at,
                    plan.procedure,
                    &plan.bindings,
                    &actuals,
                    depth,
                    &mut 0,
                    &mut branch_output,
                );
                if let Some(joined) = &mut joined {
                    State::join_values(joined, &branch, &mut output, &branch_output);
                } else {
                    output = branch_output;
                    joined = Some(branch);
                }
            }
            if let Some(joined) = joined {
                *state = joined;
            }
            return output;
        }
        let typ = self.typ(callee, frame);
        if let Type::Function(signature, captured) = typ.storage_shape() {
            if callable.callable == 0 {
                self.gap(at, "callback initialization is unknown");
            }
            for input in &inputs {
                let data = self.snapshot(state, input, at, &mut BTreeSet::new(), 0);
                self.valid(state, &data, at, frame);
            }
            let mut bindings = frame.bindings.clone();
            for (name, typ) in captured {
                if concrete(typ) {
                    bindings.insert(name.clone(), typ.clone());
                }
            }
            let results = self
                .r
                .fields(*signature, "results")
                .into_iter()
                .enumerate()
                .map(|(i, (_, annotation))| {
                    let typ = annotation
                        .map(|annotation| self.r.specialized_type(annotation, &bindings))
                        .unwrap_or(Type::Unknown);
                    if typ.is_unknown() {
                        self.r
                            .specialized_value_result(at, i, &bindings, &mut HashSet::new())
                    } else {
                        typ
                    }
                })
                .collect::<Vec<_>>();
            let repeated = !state.opaque_calls.insert(at);
            if repeated && results.iter().any(|typ| self.reference_type(typ, 0)) {
                self.gap(
                    at,
                    "repeated opaque callback result needs generation tracking",
                );
            }
            return results
                .iter()
                .enumerate()
                .map(|(i, typ)| self.owned_shape(state, typ, at, i, vec![], 0))
                .collect();
        }
        self.gap(at, "call target has no available safety summary");
        for input in &inputs {
            self.valid(state, input, at, frame);
        }
        vec![Value {
            unknown: true,
            ..Value::default()
        }]
    }
    pub(super) fn apply_callee(
        &mut self,
        branch: &mut State,
        frame: &mut Frame,
        at: Ref,
        procedure: Ref,
        bindings: &Substitutions,
        actuals: &[Value],
        depth: usize,
        next_slot: &mut usize,
        output: &mut Vec<Value>,
    ) {
        let mut summary = self.procedure(procedure, bindings.clone(), EntryFacts::new(), depth + 1);
        if !summary.pointer_conditions.is_empty() || !summary.callback_conditions.is_empty() {
            let facts = self.entry_facts(branch, actuals, at);
            if !facts.is_empty() {
                summary = self.procedure(procedure, bindings.clone(), facts, depth + 1);
            }
        }
        let input_state = branch.clone();
        self.check_effect_aliases(branch, actuals, &summary, at);
        for required in &summary.pointer_preconditions {
            let pointer = self.project_input(branch, actuals, required, at);
            frame.pointer_preconditions.extend(
                pointer
                    .refs
                    .iter()
                    .filter(|origin| matches!(origin, Origin::Input(..)))
                    .cloned(),
            );
            if pointer.pointer & NIL != 0
                && !(pointer.pointer == NIL | NON_NIL
                    && !pointer.pointer_guarded
                    && !pointer.refs.is_empty()
                    && pointer.refs.iter().all(|o| matches!(o, Origin::Input(..))))
            {
                self.issue(
                    at,
                    None,
                    frame,
                    "pointer argument may be nil at an access in the called procedure",
                );
            } else if pointer.pointer == 0 {
                self.gap(at, "pointer argument validity could not be established");
            }
        }
        frame
            .pointer_conditions
            .extend(summary.pointer_conditions.iter().flat_map(|required| {
                self.project_input(branch, actuals, required, at)
                    .refs
                    .into_iter()
                    .filter(|o| matches!(o, Origin::Input(..)))
            }));
        frame.callback_conditions.extend(
            summary
                .callback_conditions
                .iter()
                .flat_map(|required| self.project_input(branch, actuals, required, at).callbacks),
        );
        for origin in &summary.invoked_callbacks {
            let callback = self.project_input(branch, actuals, origin, at);
            frame.invoked_callbacks.extend(callback.callbacks);
            if callback.callable == 0 {
                self.gap(at, "callback argument initialization could not be established");
            }
        }
        for (released, read) in &summary.conflicts {
            let released = self.project_input(branch, actuals, released, at);
            let read = self.project_input(branch, actuals, read, at);
            for a in &released.refs {
                for b in &read.refs {
                    if a == b {
                        self.issue(
                            at,
                            Some(a),
                            frame,
                            "callee may read storage after releasing an aliased argument",
                        );
                    } else if matches!(a, Origin::Input(..)) && matches!(b, Origin::Input(..)) {
                        frame.conflicts.insert((a.clone(), b.clone()));
                        self.gap(
                            at,
                            "callee release/read ordering requires a disjoint-input alias proof",
                        );
                    }
                }
            }
        }
        for origin in &summary.reads {
            let value = self.project_input(branch, actuals, origin, at);
            self.valid(branch, &value, at, frame);
        }
        for (origin, life) in &summary.input_life {
            if life & DEAD != 0 {
                let value = self.project_input(branch, actuals, origin, at);
                self.release(branch, &value, at, frame);
                if life & LIVE != 0 {
                    for origin in value.refs {
                        *branch.life.entry(origin).or_default() |= LIVE;
                    }
                }
            }
        }
        let mut transfer = Transfer {
            at,
            slot: *next_slot,
            pure: self.r.sources[procedure.file].node(procedure.node).data["pure"] == true,
            owners: BTreeMap::new(),
            input_state,
            opaque_types: summary.opaque_types.clone(),
        };
        for (location, value) in &summary.writes {
            let Origin::Input(i, path) = &location.owner else {
                continue;
            };
            let mut projection = path.clone();
            projection.extend(location.path.clone());
            let destinations =
                self.input_destinations(&mut transfer.input_state, actuals, *i, &projection, at);
            let mut write_transfer = Transfer {
                pure: false,
                ..transfer.clone()
            };
            let value = self.instantiate(branch, value, actuals, &mut write_transfer, 0);
            self.store_memory(
                branch,
                frame,
                &destinations,
                &value,
                at,
                summary.definite_writes.contains(location),
            );
            transfer.slot = write_transfer.slot;
            transfer.owners = write_transfer.owners;
        }
        for result in &summary.results {
            output.push(self.instantiate(branch, result, actuals, &mut transfer, 0));
        }
        let mut pending = summary.graph.clone();
        for _ in 0..=summary.graph.len().min(MAX_FACTS) {
            let ready = pending
                .keys()
                .filter(|key| transfer.owners.contains_key(&key.owner))
                .cloned()
                .collect::<Vec<_>>();
            if ready.is_empty() {
                break;
            }
            for key in ready {
                let value = pending.remove(&key).unwrap_or_default();
                let owner = transfer.owners[&key.owner].clone();
                let value = self.instantiate(branch, &value, actuals, &mut transfer, 0);
                let locations = self
                    .locations(&owner)
                    .into_iter()
                    .map(|mut location| {
                        location.path.extend(key.path.clone());
                        location
                    })
                    .collect();
                self.store_memory(branch, frame, &locations, &value, at, true);
            }
        }
        for (origin, life) in &summary.escaped_life {
            if let Some(mapped) = transfer.owners.get(origin) {
                for owner in &mapped.refs {
                    if life & DEAD != 0 { branch.set_released(owner, *life); }
                    else { branch.life.insert(owner.clone(), *life); }
                }
            } else if matches!(origin, Origin::Stack(..)) {
                branch.life.insert(origin.clone(), *life);
            }
        }
        for (input, successor) in &summary.grown_inputs {
            let Some(after) = transfer.owners.get(successor) else { continue };
            let before = self.project_input(&mut transfer.input_state, actuals, input, at);
            let Some((old, new)) = before.exact_backing().zip(after.exact_backing()) else { continue };
            if let Some(name) = branch.named_owners.get(old) {
                if old != new && branch.named_owners.get(new) == Some(name) {
                    branch.named_owners.remove(old);
                }
            }
            branch.record_growth(old, new);
        }
        if !summary.complete {
            self.gap(at, "callee has unresolved safety obligations");
        }
        *next_slot = transfer.slot;
        branch.stopped = summary.terminates;
    }

    fn instantiate(
        &mut self,
        state: &mut State,
        value: &Value,
        inputs: &[Value],
        transfer: &mut Transfer,
        depth: usize,
    ) -> Value {
        if depth > 24 {
            self.gap(
                transfer.at,
                "result shape is deeper than the prototype limit",
            );
            return Value {
                unknown: true,
                ..Value::default()
            };
        }
        let mut out = Value {
            refs: BTreeSet::new(),
            read_versions: None,
            conditional: BTreeSet::new(),
            // Rebuild placement facts below using caller-side identities.
            array_owners: vec![],
            locations: BTreeSet::new(),
            fields: BTreeMap::new(),
            callbacks: BTreeSet::new(),
            ..value.clone()
        };
        if let Some((site, slot, path)) = &value.opaque {
            let origin = Origin::Opaque(*site, *slot, path.clone());
            let existing = transfer.owners.get(&origin).and_then(|mapped| mapped.opaque.clone());
            let root = existing.filter(|_| !transfer.pure).unwrap_or_else(|| {
                let new = Origin::Opaque(transfer.at, transfer.slot, vec![]);
                if let Some(typ) = transfer.opaque_types.get(&origin).cloned() {
                    if matches!(typ.storage_shape(), Type::Array {elem, ..} if self.reference_type(elem, 0)) {
                        state.life.entry(new.clone()).or_insert(LIVE);
                    }
                    state.opaque_types.insert(new, typ);
                }
                let root = (transfer.at, transfer.slot, vec![]);
                transfer.slot += 1;
                if !transfer.pure {
                    transfer.owners.insert(origin.clone(), Value { opaque: Some(root.clone()), ..Value::default() });
                }
                root
            });
            if !transfer.pure && value.conditional.contains(&origin) {
                out.conditional.insert(Origin::Opaque(root.0, root.1, root.2.clone()));
            }
            out.opaque = Some(root);
        }
        if !value.callbacks.is_empty() {
            out.callable = if value.targets.is_empty() && !value.opaque_callable {
                value.callable & NIL
            } else {
                value.callable
            };
            for origin in &value.callbacks {
                let callback =
                    self.project_input(&mut transfer.input_state, inputs, origin, transfer.at);
                out.callable |= callback.callable;
                out.opaque_callable |= callback.opaque_callable;
                out.targets.extend(&callback.targets);
                out.callbacks.extend(callback.callbacks);
            }
        }
        let mut mapped = BTreeMap::new();
        let mut pure_owner = None;
        let transfer_conditionals = &value.conditional;
        for origin in &value.refs {
            match origin {
                Origin::Input(..) => {
                    let value =
                        self.project_input(&mut transfer.input_state, inputs, origin, transfer.at);
                    state.opaque_types.extend(
                        transfer
                            .input_state
                            .opaque_types
                            .iter()
                            .map(|(origin, typ)| (origin.clone(), typ.clone())),
                    );
                    if transfer_conditionals.contains(origin) {
                        out.conditional.extend(value.refs.iter().cloned());
                    }
                    out.join(&value);
                    mapped.insert(origin.clone(), value);
                }
                origin if matches!(origin, Origin::Owned(..) | Origin::Opaque(..))
                    || transfer.pure && (matches!(origin, Origin::Static) || self.promoted_default_literal(origin)) =>
                {
                    let previous = if transfer.pure {
                        pure_owner.clone()
                    } else {
                        transfer.owners.get(origin).cloned()
                    };
                    let fresh = previous.unwrap_or_else(|| {
                        let v = if let Origin::Opaque(..) = origin {
                            let new = Origin::Opaque(transfer.at, transfer.slot, vec![]);
                            if let Some(typ) = transfer.opaque_types.get(origin).cloned() {
                                state.opaque_types.insert(new.clone(), typ);
                            }else{self.gap(transfer.at,"opaque result type metadata is unavailable for this specialization");}
                            if state.life.contains_key(&new) {
                                self.gap(
                                    transfer.at,
                                    "repeated opaque callback result needs generation tracking",
                                );
                            }
                            state.life.insert(new.clone(), LIVE);
                            Value {
                                refs: BTreeSet::from([new.clone()]),
                                locations: BTreeSet::from([Location {
                                    owner: new,
                                    path: vec![],
                                }]),
                                ..Value::default()
                            }
                        } else {
                            self.fresh(state, transfer.at, transfer.slot)
                        };
                        transfer.slot += 1;
                        v
                    });
                    if transfer.pure {
                        pure_owner = Some(fresh.clone());
                        out.view = false;
                    } else {
                        if transfer_conditionals.contains(origin) {
                            out.conditional.extend(fresh.refs.iter().cloned());
                        }
                        transfer.owners.insert(origin.clone(), fresh.clone());
                    }
                    mapped.insert(origin.clone(), fresh.clone());
                    out.join(&fresh);
                }
                origin => {
                    out.refs.insert(origin.clone());
                }
            }
        }
        for location in &value.locations {
            if let Some(actual) = mapped.get(&location.owner) {
                for mut target in self.locations(actual) {
                    // Input locations already include pointer indirection.
                    let path = if matches!(location.owner, Origin::Input(..))
                        && location.path.first().is_some_and(|p| p == "^")
                    {
                        &location.path[1..]
                    } else {
                        &location.path
                    };
                    target.path.extend_from_slice(path);
                    out.locations.insert(target);
                }
            }
        }
        // Fresh's root is replaced by exact pointer/view locations if present.
        if !value.locations.is_empty() {
            out.locations.retain(|l| {
                !l.path.is_empty() || value.locations.iter().any(|v| v.path.is_empty())
            });
        }
        for (name, field) in &value.fields {
            if transfer.pure && value.refs.is_empty() && name == "[]" && !field.refs.is_empty() {
                // Promotion of an inline array clones each populated header
                // independently. Distinguish small results' concrete slots.
                if let Some(length) = value.length.filter(|&n| n <= 8 && n + state.life.len() < MAX_FACTS) {
                    for i in 0..length {
                        let key = format!("[{i}]");
                        if !value.fields.contains_key(&key) {
                            let item = self.instantiate(state, field, inputs, transfer, depth + 1);
                            out.fields.insert(key, item);
                        }
                    }
                    continue;
                }
            }
            let mut item = self.instantiate(state, field, inputs, transfer, depth + 1);
            if transfer.pure && value.refs.is_empty() && name == "[]" && value.length != Some(1) {
                // A compact wildcard describes the entire remaining group. A
                // single selected element cannot discharge that obligation.
                mark_wildcard_owners(&mut item, transfer.at, &mut out.array_owners);
            }
            out.fields.insert(name.clone(), item);
        }
        if !transfer.pure {
            for owner in &value.array_owners {
                if let Some(mapped) = transfer.owners.get(owner) {
                    out.array_owners.extend(mapped.refs.iter().cloned());
                }
            }
        }
        if !out.array_owners.is_empty() {
            state.has_array_owners = true;
        }
        if !out.refs.is_empty() && !out.fields.is_empty() {
            let locations = self.locations(&out);
            for location in locations {
                if matches!(location.owner, Origin::Owned(..)) {
                    let contents = if location.path.last().is_some_and(|p| p == "^") {
                        out.fields.get("^").cloned().unwrap_or_default()
                    } else {
                        Value {
                            fields: out.fields.clone(),
                            ..Value::default()
                        }
                    };
                    state.heap.insert(location, contents);
                }
            }
        }
        out
    }
}
