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
                callable: facts.map_or(NON_NIL, |(callback, _)| callback),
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
                    facts.map_or(NON_NIL, |(_, pointer)| pointer)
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
    pub(super) fn expr(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        at: Ref,
        depth: usize,
    ) -> Value {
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
                if matches!(base_type.storage_shape(), Type::BigRational)
                    && matches!(name.as_str(), "numerator" | "denominator")
                {
                    return self.fresh(state, at, 0);
                }

                if matches!(base_type.storage_shape(), Type::Pointer(_)) {
                    self.pointer_access(state, &value, at, frame);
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
            "Index" | "MatrixIndex" | "Slice" | "Deref" => {
                if kind != "Deref" {
                    self.check_bounds(at, frame);
                }
                let Some(base) = self.role(at, "expr") else {
                    self.gap(at, "storage base is unresolved");
                    return Value::default();
                };
                let mut value = self.expr(state, frame, base, depth + 1);
                if matches!(self.typ(base, frame).storage_shape(), Type::Pointer(_)) {
                    self.pointer_access(state, &value, at, frame);
                }
                for role in ["index", "low", "high", "max"] {
                    if let Some(e) = self.role(at, role) {
                        self.expr(state, frame, e, depth + 1);
                    }
                }
                self.valid_head(state, &value, at, frame);
                if kind == "Slice" {
                    if value.refs.is_empty() {
                        value = self.local_address(state, base, at);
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
                        let key = self.index_key(self.role(at, "index"), frame);
                        self.indexed(self.locations(&value), &key)
                    };
                    return self.load_memory(state, &locations, &typ, at);
                }
                if kind == "Index" {
                    let key = self.index_key(self.role(at, "index"), frame);
                    if let Some((site, slot, mut path)) = value.opaque {
                        path.push(key.clone());
                        return self.owned_shape(state, &typ, site, slot, path, 0);
                    }
                    if key == "[]" {
                        let mut item = Value::default();
                        for value in value.fields.values() {
                            item.join(value);
                        }
                        return item;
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
                let fields = self.r.record_fields(&typ);
                let mut value = self.zero(&typ, 0);
                for (i, item) in self.group(at, "elems").into_iter().enumerate() {
                    let (name, expr) = if self.kind(item) == "FieldValue" {
                        (
                            self.role(item, "field").map(|f| self.text(f).to_string()),
                            self.role(item, "value").unwrap_or(item),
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
            "Ternary" | "WhenExpr" => {
                if let Some(condition) = self.role(at, "cond") {
                    self.expr(state, frame, condition, depth + 1);
                    if let Some(selected) = self.r.context_condition(condition, &frame.bindings) {
                        if let Some(e) = self.role(at, if selected { "x" } else { "y" }) {
                            return self.expr(state, frame, e, depth + 1);
                        }
                    }
                }
                if kind == "WhenExpr" {
                    self.gap(
                        at,
                        "compile-time conditional expression is not yet selected",
                    );
                    frame.uncertain += 1;
                }
                let mut other = state.clone();
                let mut value = self
                    .role(at, "x")
                    .map(|r| self.expr(state, frame, r, depth + 1))
                    .unwrap_or_default();
                if let Some(r) = self.role(at, "y") {
                    value.join(&self.expr(&mut other, frame, r, depth + 1));
                }
                if kind == "WhenExpr" {
                    frame.uncertain -= 1;
                    value.unknown = true;
                }
                state.join(&other);
                value
            }
            "Paren" | "Run" | "Runtime" | "AutoCast" | "OrPanic" | "FieldValue" => self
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
            "Unary" => {
                let Some(expr) = self.role(at, "expr") else {
                    return Value::default();
                };
                let value = self.expr(state, frame, expr, depth + 1);
                if self.r.sources[at.file].node(at.node).op == "&" {
                    if self.kind(expr) == "Ident" {
                        self.local_address(state, expr, at)
                    } else {
                        self.gap(
                            at,
                            "address of a projected expression needs an exact borrow location",
                        );
                        Value {
                            unknown: true,
                            ..value
                        }
                    }
                } else {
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
                } else if self.reference_type(&typ, 0) {
                    self.gap(at, "reference-valued arithmetic needs an ownership model");
                    value.unknown = true;
                    value
                } else {
                    Value::default()
                }
            }
            "Directive" | "Implicit" | "ImplicitSelector" | "TypeidType" | "PolyType"
            | "ArrayType" | "SliceType" | "DynamicArrayType" | "StructType" | "ProcedureType"
            | "PointerType" | "MapType" | "SetType" => Value::default(),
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
    pub(super) fn values(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        expr: Ref,
        depth: usize,
    ) -> Vec<Value> {
        if matches!(self.kind(expr), "SwitchExpr" | "CompileSwitchExpr") {
            self.switch_values(state, frame, expr, depth + 1)
        } else if self.kind(expr) == "Call" {
            self.call(state, frame, expr, depth + 1)
        } else {
            vec![self.expr(state, frame, expr, depth + 1)]
        }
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
        let mut arguments = BTreeMap::new();
        let mut inputs = Vec::new();
        for arg in &args {
            let value = self.expr(state, frame, *arg, depth + 1);
            arguments.insert(self.role(*arg, "value").unwrap_or(*arg), value.clone());
            inputs.push(value);
        }
        let library = ["core:slice", "core:strings", "core:mem", "thor:big"]
            .into_iter()
            .find_map(|lib| {
                crate::evaluation::library_member(self.r, callee, lib)
                    .filter(|_| crate::privileges::verified_library(self.r, callee, lib))
                    .map(|name| (lib, name))
            });
        let name = builtin
            .as_deref()
            .or_else(|| library.as_ref().map(|(_, name)| name.as_str()))
            .unwrap_or("");
        match name {
            "panic" | "unreachable" => {
                state.stopped = true;
                return vec![];
            }
            "len" | "cap" | "size_of" | "align_of" | "type_of" | "typeid_of" | "offset_of" => {
                for (arg, value) in args.iter().zip(&inputs) {
                    if matches!(self.typ(*arg, frame).storage_shape(), Type::Pointer(elem) if !matches!(elem.storage_shape(),Type::Array{..}|Type::Fixed{..}|Type::Vector{..}))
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
                            self.role(args[1], "value").unwrap_or(args[1]),
                            &frame.bindings,
                            None,
                        ) == Some(Constant::Integer(0))
                    {
                        return vec![Value::default()];
                    }
                }
                let mut value = self.fresh(state, at, 0);
                let typ = self.typ(at, frame);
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
                    inputs.last().cloned()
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
                        let arg = self.role(*arg, "value").unwrap_or(*arg);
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
            "assert" | "min" | "max" | "abs" | "clamp" => {
                for input in &inputs {
                    self.valid(state, input, at, frame);
                }
                let typ = self.typ(at, frame);
                return vec![if self.reference_type(&typ, 0) {
                    let mut value = Value::default();
                    for v in &inputs {
                        value.join(v);
                    }
                    value
                } else {
                    Value::default()
                }];
            }
            "copy" => {
                for input in &inputs {
                    self.valid_head(state, input, at, frame);
                }
                if args.first().is_none_or(|arg| {
                    let typ = self.typ(*arg, frame);
                    typ.element().is_none_or(|elem| {
                        self.reference_type(elem, 0) || self.contains_callback(elem, 0)
                    })
                }) {
                    self.gap(at,"bulk copy of reference-containing elements needs a verified cell-transfer contract");
                }
                return vec![Value::default()];
            }
            "append" | "resize" | "reserve" => {
                self.grow(state, frame, at, name, &args, &inputs);
                return vec![Value::default(), Value::default()];
            }
            _ => {}
        }
        if self.r.denotes_type(callee) || self.r.logical_constructor(at).is_some() {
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
                if let Some(arg) = args.first() {
                    let source = self.typ(*arg, frame);
                    let key = variant_key(&source);
                    return vec![Value {
                        fields: BTreeMap::from([(
                            key,
                            inputs.into_iter().next().unwrap_or_default(),
                        )]),
                        ..Value::default()
                    }];
                }
            }
            return vec![inputs.into_iter().next().unwrap_or_default()];
        }
        let callable = self.expr(state, frame, callee, depth + 1);
        if !callable.callable_guarded {
            frame
                .callback_preconditions
                .extend(callable.callbacks.iter().cloned());
        }
        if callable.callable & NIL != 0 {
            self.issue(
                at,
                None,
                frame,
                "callback may be nil at this call; initialize it or guard it against nil",
            );
        }
        let mut plans = self.r.call_plans(at, &frame.bindings);
        if !callable.targets.is_empty() {
            plans = self.r.call_plans_for_targets(
                at,
                &frame.bindings,
                &callable.targets.iter().copied().collect::<Vec<_>>(),
            );
        }
        plans.retain(|plan| self.kind(plan.procedure) == "Procedure");
        let mut output: Vec<Value> = vec![];
        if !plans.is_empty() {
            let original = state.clone();
            let mut joined = None;
            if plans.len() > 8 {
                self.gap(at, "more than eight callback alternatives");
                return vec![Value {
                    unknown: true,
                    ..Value::default()
                }];
            }
            for plan in plans {
                let mut summary = self.procedure(
                    plan.procedure,
                    plan.bindings.clone(),
                    EntryFacts::new(),
                    depth + 1,
                );
                let mut branch = original.clone();
                let mut actuals = vec![];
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
                        let v = arguments
                            .get(actual)
                            .cloned()
                            .unwrap_or_else(|| self.expr(&mut branch, frame, *actual, depth + 1));
                        if pack {
                            value.fields.insert(format!("[{j}]"), v);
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
                if !summary.pointer_conditions.is_empty() || !summary.callback_conditions.is_empty()
                {
                    let facts = self.entry_facts(&branch, &actuals, at);
                    if !facts.is_empty() {
                        summary =
                            self.procedure(plan.procedure, plan.bindings.clone(), facts, depth + 1);
                    }
                }
                let input_state = branch.clone();
                for required in &summary.pointer_preconditions {
                    let pointer = self.project_input(&mut branch, &actuals, required, at);
                    frame.pointer_preconditions.extend(
                        pointer
                            .refs
                            .iter()
                            .filter(|origin| matches!(origin, Origin::Input(..)))
                            .cloned(),
                    );
                    if pointer.pointer & NIL != 0 {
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
                        self.project_input(&mut branch, &actuals, required, at)
                            .refs
                            .into_iter()
                            .filter(|o| matches!(o, Origin::Input(..)))
                    }));
                frame
                    .callback_conditions
                    .extend(summary.callback_conditions.iter().flat_map(|required| {
                        self.project_input(&mut branch, &actuals, required, at)
                            .callbacks
                    }));
                for required in &summary.callback_preconditions {
                    let callback = self.project_input(&mut branch, &actuals, required, at);
                    frame
                        .callback_preconditions
                        .extend(callback.callbacks.iter().cloned());
                    if callback.callable & NIL != 0 {
                        self.issue(at,None,frame,"callback argument may be nil at a call in the called procedure; guard it against nil");
                    } else if callback.callable == 0 {
                        self.gap(
                            at,
                            "callback argument initialization could not be established",
                        );
                    }
                }
                for (released, read) in &summary.conflicts {
                    let released = self.project_input(&mut branch, &actuals, released, at);
                    let read = self.project_input(&mut branch, &actuals, read, at);
                    for a in &released.refs {
                        for b in &read.refs {
                            if a == b {
                                self.issue(
                                    at,
                                    Some(a),
                                    frame,
                                    "callee may read storage after releasing an aliased argument",
                                );
                            } else if matches!(a, Origin::Input(..))
                                && matches!(b, Origin::Input(..))
                            {
                                frame.conflicts.insert((a.clone(), b.clone()));
                                self.gap(at,"callee release/read ordering requires a disjoint-input alias proof");
                            }
                        }
                    }
                }
                for origin in &summary.reads {
                    let value = self.project_input(&mut branch, &actuals, origin, at);
                    self.valid(&branch, &value, at, frame);
                }
                for (origin, life) in &summary.input_life {
                    if life & DEAD != 0 {
                        let value = self.project_input(&mut branch, &actuals, origin, at);
                        self.release(&mut branch, &value, at, frame);
                        if life & LIVE != 0 {
                            for origin in value.refs {
                                *branch.life.entry(origin).or_default() |= LIVE;
                            }
                        }
                    }
                }
                let mut transfer = Transfer {
                    at,
                    slot: 0,
                    pure: self.r.sources[plan.procedure.file]
                        .node(plan.procedure.node)
                        .data["pure"]
                        == true,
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
                    let destinations = self.input_destinations(
                        &mut transfer.input_state,
                        &actuals,
                        *i,
                        &projection,
                        at,
                    );
                    let mut write_transfer = Transfer {
                        pure: false,
                        ..transfer.clone()
                    };
                    let value =
                        self.instantiate(&mut branch, value, &actuals, &mut write_transfer, 0);
                    self.store_memory(
                        &mut branch,
                        &destinations,
                        &value,
                        at,
                        summary.definite_writes.contains(location),
                    );
                    transfer.slot = write_transfer.slot;
                    transfer.owners = write_transfer.owners;
                }
                output.resize(output.len().max(summary.results.len()), Value::default());
                for (out, result) in output.iter_mut().zip(&summary.results) {
                    out.join(&self.instantiate(&mut branch, result, &actuals, &mut transfer, 0));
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
                        let value =
                            self.instantiate(&mut branch, &value, &actuals, &mut transfer, 0);
                        let locations = self
                            .locations(&owner)
                            .into_iter()
                            .map(|mut location| {
                                location.path.extend(key.path.clone());
                                location
                            })
                            .collect();
                        self.store_memory(&mut branch, &locations, &value, at, true);
                    }
                }
                for (origin, life) in &summary.escaped_life {
                    if let Some(mapped) = transfer.owners.get(origin) {
                        for owner in &mapped.refs {
                            branch.life.insert(owner.clone(), *life);
                        }
                    } else if matches!(origin, Origin::Stack(..)) {
                        branch.life.insert(origin.clone(), *life);
                    }
                }
                if !summary.complete {
                    self.gap(at, "callee has unresolved safety obligations");
                }
                branch.stopped = summary.terminates;
                if let Some(joined) = &mut joined {
                    State::join(joined, &branch);
                } else {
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
            locations: BTreeSet::new(),
            fields: BTreeMap::new(),
            callbacks: BTreeSet::new(),
            ..value.clone()
        };
        if let Some((site, slot, path)) = &value.opaque {
            let new = Origin::Opaque(transfer.at, transfer.slot, vec![]);
            if let Some(typ) = transfer
                .opaque_types
                .get(&Origin::Opaque(*site, *slot, path.clone()))
                .cloned()
            {
                state.opaque_types.insert(new, typ);
            }
            out.opaque = Some((transfer.at, transfer.slot, vec![]));
            transfer.slot += 1;
        }
        if !value.callbacks.is_empty() {
            out.callable = if value.targets.is_empty() {
                value.callable & NIL
            } else {
                value.callable
            };
            for origin in &value.callbacks {
                let callback =
                    self.project_input(&mut transfer.input_state, inputs, origin, transfer.at);
                out.callable |= callback.callable;
                out.targets.extend(&callback.targets);
                out.callbacks.extend(callback.callbacks);
            }
        }
        let mut mapped = BTreeMap::new();
        let mut pure_owner = None;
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
                    out.join(&value);
                    mapped.insert(origin.clone(), value);
                }
                Origin::Owned(..) | Origin::Opaque(..) | Origin::Static
                    if transfer.pure
                        || matches!(origin, Origin::Owned(..) | Origin::Opaque(..)) =>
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
            out.fields.insert(
                name.clone(),
                self.instantiate(state, field, inputs, transfer, depth + 1),
            );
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
