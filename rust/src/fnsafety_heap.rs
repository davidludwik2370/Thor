//! Bounded field/element storage. Header copies share cells; inline copies carry
//! independent fields. Unknown indices weakly update overlapping cells.
use super::*;

pub(super) fn stored(state: &State, location: &Location) -> Option<Value> {
    if let Some(value) = state.heap.get(location) {
        return Some(value.clone());
    }
    if let Origin::Stack(symbol) = &location.owner {
        if location.path == ["^"] {
            return state.env.get(symbol).cloned();
        }
    }
    let (last, prefix) = location.path.split_last()?;
    if last.starts_with('[') && last != "[]" {
        let mut path = prefix.to_vec();
        path.push("[]".into());
        if let Some(value) = state.heap.get(&Location {
            owner: location.owner.clone(),
            path,
        }) {
            return Some(value.clone());
        }
    }
    if let Some(parent) = stored(
        state,
        &Location {
            owner: location.owner.clone(),
            path: prefix.to_vec(),
        },
    ) {
        if parent.unknown {
            return Some(Value {
                unknown: true,
                ..Value::default()
            });
        }
        if last == "[]" {
            // Compound literals initially keep their indexed cells inline. A
            // runtime index can read any one of them, including a prior alias.
            return parent
                .fields
                .into_iter()
                .filter(|(key, _)| key.starts_with('['))
                .map(|(_, value)| value)
                .reduce(|mut combined, value| {
                    combined.join(&value);
                    combined
                });
        }
        if let Some(value) = parent.fields.get(last).or_else(|| {
            last.starts_with('[')
                .then(|| parent.fields.get("[]"))
                .flatten()
        }) {
            return Some(value.clone());
        }
    }
    None
}

/// An unmaterialized input or callback-result cell still contains the
/// caller's value. A weak write may leave that value in place.
pub(super) fn before_write(state: &State, location: &Location, initial: Option<&Value>) -> Value {
    stored(state, location).or_else(||initial.cloned()).unwrap_or_else(|| Value {
        unknown: matches!(location.owner, Origin::Input(..) | Origin::Opaque(..)),
        pointer: NIL,
        callable: NIL,
        ..Value::default()
    })
}

fn overlap(a: &[String], b: &[String]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).all(|(a, b)| {
            a == b || a == "[]" && b.starts_with('[') || b == "[]" && a.starts_with('[')
        })
}
fn insert_path(value: &mut Value, path: &[String], item: Value) {
    if let Some((first, rest)) = path.split_first() {
        insert_path(value.fields.entry(first.clone()).or_default(), rest, item)
    } else {
        *value = item
    }
}

impl Check<'_, '_> {
    pub(super) fn pointer_access(
        &mut self,
        state: &State,
        value: &Value,
        at: Ref,
        frame: &mut Frame,
    ) {
        self.valid_head(state, value, at, frame);
        if !value.pointer_guarded {
            frame.pointer_preconditions.extend(
                value
                    .refs
                    .iter()
                    .filter(|origin| matches!(origin, Origin::Input(..)))
                    .cloned(),
            );
        }
        if value.pointer & NIL != 0
            && !(value.pointer == NIL | NON_NIL
                && !value.pointer_guarded
                && !value.refs.is_empty()
                && value.refs.iter().all(|o| matches!(o, Origin::Input(..))))
        {
            self.issue(
                at,
                None,
                frame,
                "pointer may be nil at this access; initialize it or guard it against nil",
            );
        } else if value.refs.is_empty() && value.locations.is_empty() {
            self.gap(at, "pointer access has no tracked valid storage provenance");
        }
    }
    pub(super) fn check_bounds(&mut self, at: Ref, _frame: &Frame) {
        // The native global switch disables even explicit #bounds_check.
        // A lexical annotation must not be mistaken for a static proof.
        if self.r.flags.iter().any(|flag| flag == "-no-bounds-check") {
            // Explicit command-line opt-out of the full memory-safety
            // guarantee. Other ownership/liveness checks still apply.
            return;
        }
        let mut enabled = true;
        let source = &self.r.sources[at.file];
        for node in std::iter::once(at.node).chain(source.ancestors(at.node)) {
            match source.node(node).data["bounds_check"].as_i64() {
                Some(-1) => {
                    enabled = false;
                    break;
                }
                Some(1) => {
                    enabled = true;
                    break;
                }
                _ => {}
            }
            if source.node(node).kind == "Procedure" {
                if let Some(state) = source
                    .role(node, "type")
                    .and_then(|node| source.node(node).data["bounds_check"].as_i64())
                {
                    if state != 0 {
                        enabled = state == 1;
                    }
                }
                break;
            }
        }
        if !enabled && self.guarded_string_slice(at).is_none() {
            self.gap(
                at,
                "bounds checks are disabled and a static bounds proof is unavailable",
            );
        }
    }

    fn length_operand(&self, node: Ref) -> Option<Ref> {
        if self.kind(node) != "Call" || !self.r.native_builtin(self.role(node, "callee")?, "len") {
            return None;
        }
        let args = self.group(node, "args");
        let [arg] = args.as_slice() else {
            return None;
        };
        (self.kind(*arg) == "Ident").then_some(self.symbol(*arg))
    }

    /// A prefix range needs only len(whole) >= len(part). Prove that
    /// fact from the actual predicate body and a direct return in its true arm.
    /// Restrict both arguments to string parameters passed by value; there is
    /// no intervening statement that could replace either header.
    fn guarded_string_slice(&mut self, at: Ref) -> Option<()> {
        if self.kind(at) != "Slice" || self.role(at, "max").is_some() {
            return None;
        }
        let source = &self.r.sources[at.file];
        let mut ancestors = source.ancestors(at.node);
        let ret = ancestors.next()?;
        let block = ancestors.next()?;
        let branch = ancestors.next()?;
        if source.node(ret).kind != "Return"
            || source.group(ret, "values") != [at.node]
            || source.node(block).children.as_slice() != [ret]
            || source.node(branch).kind != "If"
            || source.role(branch, "body") != Some(block)
        {
            return None;
        }
        let cond = self.role(Ref { node: branch, ..at }, "cond")?;
        if self.kind(cond) != "Call" {
            return None;
        }
        let args = self.group(cond, "args");
        let [whole, part] = args.as_slice() else {
            return None;
        };
        if ![whole, part].iter().all(|arg| {
            self.kind(**arg) == "Ident"
                && self
                    .r
                    .symbol(**arg)
                    .is_some_and(|i| self.r.symbols[i].parameter)
                && matches!(self.r.type_of(**arg).storage_shape(), Type::String { .. })
        }) {
            return None;
        }
        let base = self.role(at, "expr")?;
        if self.kind(base) != "Ident" || self.symbol(base) != self.symbol(*whole) {
            return None;
        }
        let low = self.role(at, "low")?;
        if self.role(at, "high").is_some() || self.length_operand(low)? != self.symbol(*part) {
            return None;
        }
        let callee = self.role(cond, "callee")?;
        let target = direct_procedure(self.r, callee)?;
        let signature = self.role(target, "type")?;
        let params = self.role(signature, "params")?;
        let params = self.r.sources[params.file]
            .node(params.node)
            .children
            .iter()
            .flat_map(|n| self.group(Ref { node: *n, ..params }, "names"))
            .collect::<Vec<_>>();
        let [first, second] = params.as_slice() else {
            return None;
        };
        let body = self.role(target, "body")?;
        let [statement] = self.r.sources[body.file]
            .node(body.node)
            .children
            .as_slice()
        else {
            return None;
        };
        let ret = Ref {
            node: *statement,
            ..body
        };
        if self.kind(ret) != "Return" {
            return None;
        }
        let values = self.group(ret, "values");
        let [value] = values.as_slice() else {
            return None;
        };
        let cmp = if self.r.sources[value.file].node(value.node).op == "&&" {
            self.role(*value, "left")?
        } else {
            *value
        };
        if self.kind(cmp) != "Binary" || self.r.sources[cmp.file].node(cmp.node).op != ">=" {
            return None;
        }
        (self.length_operand(self.role(cmp, "left")?)? == self.symbol(*first)
            && self.length_operand(self.role(cmp, "right")?)? == self.symbol(*second))
        .then_some(())
    }
    pub(super) fn target_locations(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        at: Ref,
        depth: usize,
    ) -> Option<BTreeSet<Location>> {
        if !self.step(at, frame, state, depth) {
            return None;
        }
        match self.kind(at) {
            "Ident" => {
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
                    return Some(locations);
                }
                let (root, path) = self.binding_path(at)?;
                let value = self.local_address(state, root, at);
                Some(
                    self.locations(&value)
                        .into_iter()
                        .map(|mut l| {
                            l.path.extend(path.clone());
                            l
                        })
                        .collect(),
                )
            }
            "Selector" => {
                let base = self.role(at, "expr")?;
                let field = self.text(self.role(at, "field")?).to_string();
                let typ = self.typ(base, frame);
                let locations = if matches!(typ.storage_shape(), Type::Pointer(_)) {
                    let value = self.expr(state, frame, base, depth + 1);
                    self.pointer_access(state, &value, at, frame);
                    self.locations(&value)
                } else {
                    self.target_locations(state, frame, base, depth + 1)?
                };
                Some(
                    locations
                        .into_iter()
                        .map(|mut l| {
                            l.path.push(field.clone());
                            l
                        })
                        .collect(),
                )
            }
            "Index" => {
                self.check_bounds(at, frame);
                let base = self.role(at, "expr")?;
                let typ = self.typ(base, frame);
                let locations = if matches!(
                    typ.storage_shape(),
                    Type::Array { .. } | Type::Fixed { .. } | Type::Vector { .. }
                ) {
                    self.target_locations(state, frame, base, depth + 1)?
                } else {
                    let mut value = self.expr(state, frame, base, depth + 1);
                    if let Type::Pointer(inner) = typ.storage_shape() {
                        self.pointer_access(state, &value, at, frame);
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
                    // Resolving the destination reads its header. A replaced
                    // element may already have released its old payload.
                    self.valid_head(state, &value, at, frame);
                    self.locations(&value)
                };
                if let Some(index) = self.role(at, "index") {
                    self.expr(state, frame, index, depth + 1);
                }
                let key = self.index_key(self.role(at, "index"), frame);
                Some(self.indexed(locations, &key))
            }
            "Deref" => {
                let base = self.role(at, "expr")?;
                let value = self.expr(state, frame, base, depth + 1);
                self.pointer_access(state, &value, at, frame);
                Some(self.locations(&value))
            }
            _ => None,
        }
    }
    pub(super) fn locations(&self, value: &Value) -> BTreeSet<Location> {
        if !value.locations.is_empty() {
            return value.locations.clone();
        }
        value
            .refs
            .iter()
            .map(|owner| Location {
                owner: owner.clone(),
                path: vec![],
            })
            .collect()
    }
    pub(super) fn index_key(&mut self, index: Option<Ref>, frame: &Frame) -> String {
        let Some(index) = index else {
            return "[]".into();
        };
        let Some(Constant::Integer(mut value)) =
            self.r.constant_value(index, &frame.bindings, None)
        else {
            return "[]".into();
        };
        if value < 0 {
            let parent = self.r.sources[index.file]
                .node(index.node)
                .parent
                .map(|node| Ref { node, ..index });
            let base = parent.and_then(|parent| self.role(parent, "expr"));
            let length = base.and_then(|base| match self.typ(base, frame).storage_shape() {
                Type::Array { length, .. } | Type::Vector { length, .. } => *length,
                _ => None,
            });
            // Negative indices in Thor address the tail. Unknown length must
            // overlap ordinary positive indices, never invent a separate cell.
            let Some(normalized) = length
                .and_then(|length| length.checked_add(value))
                .filter(|n| *n >= 0)
            else {
                return "[]".into();
            };
            value = normalized;
        }
        format!("[{value}]")
    }
    pub(super) fn indexed(&self, locations: BTreeSet<Location>, key: &str) -> BTreeSet<Location> {
        locations
            .into_iter()
            .map(|mut location| {
                // A view's last index is its base offset, not another array rank.
                if let Some(last) = location
                    .path
                    .last()
                    .and_then(|s| s.strip_prefix('@'))
                    .map(str::to_string)
                {
                    location.path.pop();
                    let next = last
                        .parse::<i128>()
                        .ok()
                        .zip(key.trim_matches(['[', ']']).parse::<i128>().ok())
                        .and_then(|(a, b)| a.checked_add(b))
                        .map(|i| format!("[{i}]"))
                        .unwrap_or("[]".into());
                    location.path.push(next);
                } else {
                    location.path.push(key.into())
                }
                location
            })
            .collect()
    }
    pub(super) fn load_memory(
        &mut self,
        state: &mut State,
        locations: &BTreeSet<Location>,
        typ: &Type,
        at: Ref,
    ) -> Value {
        let mut result: Option<Value> = None;
        for location in locations {
            if location.path.len() > 24 {
                self.gap(at, "heap projection exceeds the path-depth budget");
                result.get_or_insert_with(Value::default).unknown = true;
                continue;
            }
            let mut value = stored(state, location).unwrap_or_else(|| {
                if let Origin::Input(i, path) = &location.owner {
                    let mut path = path.clone();
                    path.extend(location.path.clone());
                    if typ.is_unknown() {
                        let element = self.projected_type(state, &location.owner, &location.path);
                        self.input_path(&element, *i, path, 0)
                    } else {
                        self.input_path(typ, *i, path, 0)
                    }
                } else if let Origin::Opaque(site, slot, path) = &location.owner {
                    let mut path = path.clone();
                    path.extend(location.path.clone());
                    let typ = if typ.is_unknown() {
                        self.projected_type(state, &location.owner, &location.path)
                    } else {
                        typ.clone()
                    };
                    if typ.is_unknown() {
                        self.gap(at, "opaque heap projection has no resolved type");
                    }
                    self.owned_shape(state, &typ, *site, *slot, path, 0)
                } else {
                    // A stack view of an opaque inline array carries its
                    // lazy element identities in the enclosing value.
                    for cut in (0..location.path.len()).rev() {
                        let prefix = Location {
                            owner: location.owner.clone(),
                            path: location.path[..cut].to_vec(),
                        };
                        if let Some(parent) = stored(state, &prefix) {
                            if let Some((site, slot, mut path)) = parent.opaque {
                                let typ = if typ.is_unknown() {
                                    self.projected_type(
                                        state,
                                        &Origin::Opaque(site, slot, path.clone()),
                                        &location.path[cut..],
                                    )
                                } else {
                                    typ.clone()
                                };
                                path.extend_from_slice(&location.path[cut..]);
                                return self.owned_shape(state, &typ, site, slot, path, 0);
                            }
                        }
                    }
                    self.zero(typ, 0)
                }
            });
            for (key, item) in &state.heap {
                if key.owner == location.owner
                    && key.path.len() >= location.path.len()
                    && overlap(&key.path[..location.path.len()], &location.path)
                    && key.path.len() > location.path.len()
                {
                    let tail = &key.path[location.path.len()..];
                    if key.path.starts_with(&location.path) {
                        insert_path(&mut value, tail, item.clone());
                    } else {
                        let mut previous = value.clone();
                        for step in tail {
                            previous = previous
                                .fields
                                .get(step)
                                .or_else(|| previous.fields.get("[]"))
                                .cloned()
                                .unwrap_or_default();
                        }
                        previous.join(item);
                        insert_path(&mut value, tail, previous);
                    }
                } else if key.owner == location.owner
                    && overlap(&key.path, &location.path)
                    && key.path != location.path
                {
                    // An exact initialized cell already includes previous weak
                    // writes. Only wildcard reads need to collect alternatives.
                    if location.path.iter().any(|key| key == "[]") {
                        value.join(item);
                    }
                }
            }
            if let Some(result) = &mut result {
                result.join(&value);
            } else {
                result = Some(value);
            }
        }
        result.unwrap_or_default()
    }
    pub(super) fn store_memory(
        &mut self,
        state: &mut State,
        frame: &Frame,
        locations: &BTreeSet<Location>,
        value: &Value,
        at: Ref,
        strong: bool,
    ) {
        let strong = strong
            && locations.len() == 1
            && !locations.iter().any(|l| l.path.iter().any(|p| p == "[]"));
        for location in locations {
            if location.owner == Origin::Static {
                self.issue(at, None, frame, "write may target read-only static storage; clone it before writing");
                continue;
            }
            if location.path.len() > 24 || state.heap.len() + state.life.len() > MAX_FACTS {
                self.gap(at, "heap storage exceeded the bounded fact budget");
                continue;
            }
            // Any write, including one replayed from a nested procedure, may
            // be skipped on another branch. Retain the typed entry projection.
            if let Origin::Input(index, base) = &location.owner {
                if !state.initial_cells.contains_key(location) {
                    let typ = self.projected_type(state, &location.owner, &location.path);
                    if !typ.is_unknown() {
                        let mut path = base.clone();
                        path.extend_from_slice(&location.path);
                        state.initial_cells.insert(location.clone(), self.input_path(&typ, *index, path, 0));
                    }
                }
            }
            if strong {
                state.definitely_written.insert(location.clone());
                state.heap.retain(|key, _| {
                    !(key.owner == location.owner && key.path.starts_with(&location.path))
                });
                state.heap.insert(location.clone(), value.clone());
            } else {
                let previous = before_write(state, location, state.initial_cells.get(location));
                let mut combined = previous;
                combined.join(value);
                state.heap.insert(location.clone(), combined);
                let keys = state
                    .heap
                    .keys()
                    .filter(|key| {
                        key.owner == location.owner
                            && key.path.len() >= location.path.len()
                            && overlap(&key.path[..location.path.len()], &location.path)
                    })
                    .cloned()
                    .collect::<Vec<_>>();
                for key in keys {
                    let mut item = value.clone();
                    for step in &key.path[location.path.len()..] {
                        item = item
                            .fields
                            .get(step)
                            .or_else(|| item.fields.get("[]"))
                            .cloned()
                            .unwrap_or_default();
                    }
                    state.heap.entry(key).or_default().join(&item);
                }
            }
            state.written.insert(location.clone());
        }
    }
    pub(super) fn local_address(&mut self, state: &mut State, base: Ref, at: Ref) -> Value {
        let symbol = self.symbol(base);
        if let Some(locations) = state.aliases.get(&symbol) {
            return Value {
                refs: locations.iter().map(|l| l.owner.clone()).collect(),
                locations: locations.clone(),
                pointer: NON_NIL,
                view: true,
                ..Value::default()
            };
        }
        self.stack_address(state, symbol, at)
    }
    pub(super) fn stack_address(&mut self, state: &mut State, symbol: Ref, at: Ref) -> Value {
        let origin = Origin::Stack(symbol);
        if state.life.get(&origin).is_some_and(|life| life & DEAD != 0) {
            self.gap(at, "repeated stack storage needs generation tracking");
        }
        state.life.insert(origin.clone(), LIVE);
        let location = Location {
            owner: origin.clone(),
            path: vec!["^".into()],
        };
        if !state.heap.contains_key(&location) {
            state.heap.insert(
                location.clone(),
                state.env.get(&symbol).cloned().unwrap_or_default(),
            );
        }
        Value {
            refs: BTreeSet::from([origin]),
            locations: BTreeSet::from([location]),
            pointer: NON_NIL,
            ..Value::default()
        }
    }
    pub(super) fn project_input(
        &mut self,
        state: &mut State,
        actuals: &[Value],
        origin: &Origin,
        at: Ref,
    ) -> Value {
        let Origin::Input(i, path) = origin else {
            return Value::default();
        };
        let mut value = actuals.get(*i).cloned().unwrap_or_default();
        for key in path {
            if key == "^" || key.starts_with('[') {
                if key != "^" && value.refs.is_empty() {
                    if let Some((site, slot, mut path)) = value.opaque {
                        let typ = self.projected_type(
                            state,
                            &Origin::Opaque(site, slot, path.clone()),
                            &[key.clone()],
                        );
                        path.push(key.clone());
                        value = self.owned_shape(state, &typ, site, slot, path, 0);
                        continue;
                    }
                    if key == "[]" {
                        let mut item = Value::default();
                        for field in value.fields.values() {
                            item.join(field)
                        }
                        value = item;
                    } else {
                        value = value
                            .fields
                            .get(key)
                            .or_else(|| value.fields.get("[]"))
                            .cloned()
                            .unwrap_or_default();
                    }
                    continue;
                }
                let locations = if key == "^" {
                    self.locations(&value)
                } else {
                    self.indexed(self.locations(&value), key)
                };
                value = self.load_memory(state, &locations, &Type::Unknown, at);
            } else if let Some(field) = value.fields.get(key) {
                value = field.clone()
            } else {
                let locations = self
                    .locations(&value)
                    .into_iter()
                    .map(|mut l| {
                        l.path.push(key.clone());
                        l
                    })
                    .collect();
                value = self.load_memory(state, &locations, &Type::Unknown, at);
            }
        }
        value
    }
    pub(super) fn input_destinations(
        &mut self,
        state: &mut State,
        actuals: &[Value],
        index: usize,
        path: &[String],
        at: Ref,
    ) -> BTreeSet<Location> {
        let mut value = actuals.get(index).cloned().unwrap_or_default();
        let mut memory: Option<BTreeSet<Location>> = None;
        for (i, key) in path.iter().enumerate() {
            let locations = if key == "^" {
                Some(self.locations(&value))
            } else if key.starts_with('[') {
                Some(self.indexed(
                    if value.refs.is_empty() {
                        memory.clone().unwrap_or_default()
                    } else {
                        self.locations(&value)
                    },
                    key,
                ))
            } else {
                memory.clone().map(|locations| {
                    locations
                        .into_iter()
                        .map(|mut l| {
                            l.path.push(key.clone());
                            l
                        })
                        .collect()
                })
            };
            if i + 1 == path.len() {
                return locations.unwrap_or_default();
            }
            if let Some(locations) = locations {
                value = self.load_memory(state, &locations, &Type::Unknown, at);
                memory = Some(locations);
            } else {
                value = value.fields.get(key).cloned().unwrap_or_default();
                memory = None;
            }
        }
        self.locations(&value)
    }
    pub(super) fn snapshot(
        &mut self,
        state: &State,
        value: &Value,
        at: Ref,
        seen: &mut BTreeSet<Origin>,
        depth: usize,
    ) -> Value {
        if depth > 24 {
            self.gap(at, "returned heap graph exceeds the shape-depth budget");
            return Value {
                unknown: true,
                ..Value::default()
            };
        }
        let mut out = value.clone();
        for (name, field) in &value.fields {
            out.fields.insert(
                name.clone(),
                self.snapshot(state, field, at, seen, depth + 1),
            );
        }
        for location in self.locations(value) {
            if !seen.insert(location.owner.clone()) {
                // A backedge retains identity; the summary exports the finite
                // reachable cell graph separately instead of unfolding it.
                continue;
            }
            for (key, item) in &state.heap {
                if key.owner == location.owner && key.path.starts_with(&location.path) {
                    let item = self.snapshot(state, item, at, seen, depth + 1);
                    let path = &key.path[location.path.len()..];
                    if path.is_empty() {
                        if location.path.last().is_some_and(|p| p == "^") {
                            out.fields.insert("^".into(), item);
                        } else {
                            out.fields.extend(item.fields);
                        }
                    } else {
                        insert_path(&mut out, path, item);
                    }
                }
            }
            seen.remove(&location.owner);
        }
        // Lazy owned elements must participate in a deep boundary check even
        // when no cell was written. Explicit replacement fields were already
        // snapshotted above and shadow old identities at that location.
        let mut roots = vec![];
        if let Some(root) = &value.opaque {
            roots.push(root.clone());
        }
        for origin in &value.refs {
            if let Origin::Opaque(site, slot, path) = origin {
                roots.push((*site, *slot, path.clone()));
            }
        }
        for (site, slot, path) in roots {
            for origin in state.life.keys() {
                let Origin::Opaque(child, child_slot, child_path) = origin else {
                    continue;
                };
                if *child != site
                    || *child_slot != slot
                    || child_path.len() <= path.len()
                    || !child_path.starts_with(&path)
                {
                    continue;
                }
                let tail = &child_path[path.len()..];
                if out.fields.contains_key(&tail[0]) {
                    continue;
                }
                let item = Value {
                    refs: BTreeSet::from([origin.clone()]),
                    locations: BTreeSet::from([Location {
                        owner: origin.clone(),
                        path: vec![],
                    }]),
                    ..Value::default()
                };
                let item = self.snapshot(state, &item, at, seen, depth + 1);
                insert_path(&mut out, tail, item);
            }
        }
        out
    }
    pub(super) fn initialize_heap(
        &mut self,
        state: &mut State,
        value: &mut Value,
        typ: &Type,
        initial: Option<Value>,
    ) {
        let Some(owner) = value.refs.first().cloned() else {
            return;
        };
        let (path, contents) = match typ.storage_shape() {
            Type::Pointer(elem) => {
                // A zero-byte allocation is permitted to return nil. Positive
                // allocations use the scratch allocator's terminating OOM guard.
                value.pointer = if self.nonzero_type(elem, 0) {
                    NON_NIL
                } else {
                    NIL | NON_NIL
                };
                (
                    vec!["^".into()],
                    initial.unwrap_or_else(|| self.zero(elem, 0)),
                )
            }
            Type::Slice(elem) | Type::Dynamic(elem) => {
                let mut contents = initial.unwrap_or_default();
                contents.refs.clear();
                contents.locations.clear();
                contents
                    .fields
                    .entry("[]".into())
                    .or_insert_with(|| self.zero(elem, 0));
                (vec![], contents)
            }
            _ => return,
        };
        value.locations = BTreeSet::from([Location {
            owner: owner.clone(),
            path: path.clone(),
        }]);
        state.heap.insert(Location { owner, path }, contents);
    }
}
