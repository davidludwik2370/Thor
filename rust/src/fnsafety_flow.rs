use super::*;

pub(super) fn joined(exits: Vec<Exit>) -> Vec<Exit> {
    let mut result: Vec<Exit> = vec![];
    for exit in exits {
        if let Some(existing) = result.iter_mut().find(|e| e.control == exit.control) {
            existing.state.join(&exit.state);
            existing.values.resize(
                existing.values.len().max(exit.values.len()),
                Value::default(),
            );
            for (to, from) in existing.values.iter_mut().zip(&exit.values) {
                to.join(from);
            }
        } else {
            result.push(exit);
        }
    }
    result
}

impl Check<'_, '_> {
    pub(super) fn branch_status(
        &mut self,
        procedure: Ref,
        bindings: &Substitutions,
    ) -> Option<bool> {
        let ancestors = self.r.sources[procedure.file]
            .ancestors(procedure.node)
            .collect::<Vec<_>>();
        let mut known = true;
        for ancestor in ancestors {
            let at = Ref {
                node: ancestor,
                ..procedure
            };
            if self.kind(at) != "When" {
                continue;
            }
            let selected = self
                .role(at, "cond")
                .and_then(|cond| self.r.context_condition(cond, bindings));
            let in_body = self.role(at, "body").is_some_and(|body| {
                self.r.sources[procedure.file]
                    .node(body.node)
                    .span
                    .contains(self.r.sources[procedure.file].node(procedure.node).span)
            });
            if selected.is_some_and(|yes| yes != in_body) {
                return Some(false);
            }
            known &= selected.is_some();
        }
        known.then_some(true)
    }
    pub(super) fn procedure(
        &mut self,
        procedure: Ref,
        bindings: Substitutions,
        entry: EntryFacts,
        _depth: usize,
    ) -> Summary {
        let key = (procedure, bindings.clone(), entry.clone());
        if let Some(summary) = self.summaries.get(&key) {
            crate::profile::count("fn_safety.summary_hits", 1);
            return summary.clone();
        }
        if !entry.is_empty()
            && self
                .summaries
                .keys()
                .chain(self.active.iter())
                .filter(|(at, sub, _)| *at == procedure && sub == &bindings)
                .count()
                >= 16
        {
            self.gap(
                procedure,
                "nullable entry specialization exceeded sixteen contexts",
            );
            return Summary::default();
        }
        if !entry.is_empty() {
            crate::profile::count("fn_safety.entry_summaries", 1);
        }
        if self.active.len() >= MAX_DEPTH && !self.active.contains(&key) {
            self.gap(
                procedure,
                "procedure specialization exceeded the call-depth budget",
            );
            return Summary::default();
        }
        if !self.active.insert(key.clone()) {
            self.recursive.insert(procedure);
            return self
                .estimates
                .get(&key)
                .cloned()
                .unwrap_or_else(|| Summary {
                    complete: true,
                    ..Summary::default()
                });
        }
        let before = self.generation;
        let mut frame = Frame {
            procedure,
            bindings,
            steps: 0,
            uncertain: 0,
            reads: BTreeSet::new(),
            conflicts: BTreeSet::new(),
            callback_preconditions: BTreeSet::new(),
            pointer_preconditions: BTreeSet::new(),
            pointer_conditions: BTreeSet::new(),
            callback_conditions: BTreeSet::new(),
        };
        match self.branch_status(procedure, &frame.bindings) {
            Some(false) => {
                self.active.remove(&key);
                let summary = Summary {
                    complete: true,
                    ..Summary::default()
                };
                self.summaries.insert(key, summary.clone());
                crate::profile::count("fn_safety.inactive", 1);
                return summary;
            }
            None => {
                self.gap(
                    procedure,
                    "enclosing compile-time branch is not yet selected",
                );
                frame.uncertain += 1;
            }
            Some(true) => {}
        }
        let mut state = State::default();
        let Some(signature) = self.role(procedure, "type") else {
            self.active.remove(&key);
            self.gap(procedure, "callee signature is unavailable");
            return Summary::default();
        };
        self.entries.push(entry);
        let fields = self.r.fields(signature, "params");
        let mut parameters = vec![];
        if let Some(params) = self.role(signature, "params") {
            let children = self.r.sources[params.file]
                .node(params.node)
                .children
                .iter()
                .copied()
                .collect::<Vec<_>>();
            for field in children {
                parameters.extend(self.group(
                    Ref {
                        node: field,
                        ..params
                    },
                    "names",
                ));
            }
        }
        for (i, name) in parameters.iter().enumerate() {
            let typ = fields
                .get(i)
                .and_then(|(_, typ)| *typ)
                .map(|at| self.r.specialized_type(at, &frame.bindings))
                .unwrap_or(Type::Unknown);
            let value = self.input(&typ, i, 0);
            let mut origins = BTreeSet::new();
            value.origins(&mut origins);
            for origin in origins {
                state.life.insert(origin, LIVE);
            }
            state.env.insert(self.symbol(*name), value);
        }
        if let Some(results) = self.role(signature, "results") {
            let children = self.r.sources[results.file]
                .node(results.node)
                .children
                .iter()
                .copied()
                .collect::<Vec<_>>();
            for field in children {
                for name in self.group(
                    Ref {
                        node: field,
                        ..results
                    },
                    "names",
                ) {
                    let typ = self.typ(name, &frame);
                    let value = self.zero(&typ, 0);
                    state.env.insert(self.symbol(name), value);
                }
            }
        }
        let pure = self.r.sources[procedure.file].node(procedure.node).data["pure"] == true;
        let exits = if let Some(body) = self.role(procedure, "body") {
            if self.r.sources[procedure.file].shared_native {
                self.gap(
                    procedure,
                    "native callee implementation has no reviewed fast safety contract",
                );
                vec![]
            } else {
                // AST nesting and interprocedural depth have separate bounds.
                self.statement(state, &mut frame, body, pure, 0)
            }
        } else {
            self.gap(procedure, "callee implementation is unavailable");
            vec![]
        };
        let mut summary = Summary {
            terminates: !exits.is_empty() && exits.iter().all(|e| e.control == Control::Stop),
            ..Summary::default()
        };
        let inputs = exits
            .iter()
            .flat_map(|e| e.state.life.keys())
            .filter(|o| matches!(o, Origin::Input(..)))
            .cloned()
            .collect::<BTreeSet<_>>();
        summary.definite_writes = exits
            .iter()
            .filter(|e| e.control != Control::Stop)
            .map(|e| e.state.written.clone())
            .reduce(|a, b| a.intersection(&b).cloned().collect())
            .unwrap_or_default();
        for mut exit in exits {
            if exit.control == Control::Stop {
                continue;
            }
            for (origin, life) in &mut exit.state.life {
                if let Origin::Stack(origin) = origin {
                    if self.r.sources[origin.file]
                        .ancestors(origin.node)
                        .find(|node| self.r.sources[origin.file].node(*node).kind == "Procedure")
                        == Some(procedure.node)
                        && origin.file == procedure.file
                    {
                        *life = DEAD;
                    }
                }
            }
            for value in &exit.values {
                self.valid(&exit.state, value, exit.at, &mut frame);
            }
            summary.results.resize(
                summary.results.len().max(exit.values.len()),
                Value::default(),
            );
            for (out, value) in summary.results.iter_mut().zip(exit.values) {
                let value = self.snapshot(&exit.state, &value, exit.at, &mut BTreeSet::new(), 0);
                self.valid(&exit.state, &value, exit.at, &mut frame);
                out.join(&value);
            }
            for origin in &inputs {
                let life = exit.state.life.get(origin).copied().unwrap_or(LIVE);
                summary
                    .input_life
                    .entry(origin.clone())
                    .and_modify(|life| {
                        *life |= exit.state.life.get(origin).copied().unwrap_or(LIVE)
                    })
                    .or_insert(life);
            }
            let mut reachable = BTreeSet::new();
            for value in summary.results.iter().chain(summary.writes.values()) {
                value.origins(&mut reachable);
            }
            for location in &exit.state.written {
                if matches!(location.owner, Origin::Input(..)) {
                    if let Some(v) = heap::stored(&exit.state, location) {
                        v.origins(&mut reachable);
                    }
                }
            }
            let mut edges: BTreeMap<Origin, Vec<&Value>> = BTreeMap::new();
            for (location, value) in &exit.state.heap {
                edges.entry(location.owner.clone()).or_default().push(value);
            }
            let mut pending = reachable.iter().cloned().collect::<Vec<_>>();
            while let Some(owner) = pending.pop() {
                for value in edges.get(&owner).into_iter().flatten() {
                    let mut children = BTreeSet::new();
                    value.origins(&mut children);
                    for child in children {
                        if reachable.insert(child.clone()) {
                            pending.push(child);
                        }
                    }
                }
            }
            for (location, value) in &exit.state.heap {
                if reachable.contains(&location.owner)
                    && !matches!(location.owner, Origin::Input(..))
                {
                    summary
                        .graph
                        .entry(location.clone())
                        .or_default()
                        .join(value);
                }
            }
            summary.opaque_types.extend(
                exit.state
                    .opaque_types
                    .iter()
                    .map(|(origin, typ)| (origin.clone(), typ.clone())),
            );
            for (origin, life) in &exit.state.life {
                if !matches!(origin, Origin::Input(..)) {
                    *summary.escaped_life.entry(origin.clone()).or_default() |= *life;
                }
            }
            for location in &exit.state.written {
                if matches!(location.owner, Origin::Input(..)) {
                    let value = heap::stored(&exit.state, location).unwrap_or_default();
                    let value =
                        self.snapshot(&exit.state, &value, exit.at, &mut BTreeSet::new(), 0);
                    summary
                        .writes
                        .entry(location.clone())
                        .or_default()
                        .join(&value);
                }
            }
        }
        let mut exported_types = BTreeSet::new();
        for value in summary
            .results
            .iter()
            .chain(summary.writes.values())
            .chain(summary.graph.values())
        {
            value.opaque_origins(&mut exported_types);
        }
        exported_types.extend(
            summary
                .graph
                .keys()
                .filter(|key| matches!(key.owner, Origin::Opaque(..)))
                .map(|key| key.owner.clone()),
        );
        summary
            .opaque_types
            .retain(|origin, _| exported_types.contains(origin));
        summary.reads = frame.reads;
        summary.conflicts = frame.conflicts;
        summary.callback_preconditions = frame.callback_preconditions;
        summary.pointer_preconditions = frame.pointer_preconditions;
        summary.pointer_conditions = frame.pointer_conditions;
        summary.callback_conditions = frame.callback_conditions;
        let mut escaped = BTreeSet::new();
        for value in summary
            .results
            .iter()
            .chain(summary.writes.values())
            .chain(summary.graph.values())
        {
            value.origins(&mut escaped);
        }
        summary
            .escaped_life
            .retain(|origin, _| escaped.contains(origin));
        summary.complete = before == self.generation;
        self.entries.pop();
        self.active.remove(&key);
        self.summaries.insert(key, summary.clone());
        summary
    }
    pub(super) fn assign(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        target: Ref,
        value: Value,
        depth: usize,
    ) {
        if self.kind(target) == "Ident" && self.text(target) == "_" {
            return;
        }
        if self.kind(target) == "Ident"
            && self
                .binding_path(target)
                .is_none_or(|(_, path)| path.is_empty())
        {
            let symbol = self.symbol(target);
            state.env.insert(symbol, value.clone());
            let location = Location {
                owner: Origin::Stack(symbol),
                path: vec!["^".into()],
            };
            if state.heap.contains_key(&location) {
                self.store_memory(state, &BTreeSet::from([location]), &value, target, true);
            }
        } else if let Some(locations) = self.target_locations(state, frame, target, depth + 1) {
            self.store_memory(state, &locations, &value, target, true);
        } else {
            self.gap(target, "assignment has no bounded storage location");
        }
    }
    pub(super) fn refine(
        &mut self,
        state: &mut State,
        condition: Ref,
        yes: bool,
        frame: &mut Frame,
    ) -> bool {
        if self.kind(condition) != "Binary" {
            return true;
        }
        let op = self.r.sources[condition.file]
            .node(condition.node)
            .op
            .clone();
        if !matches!(op.as_str(), "==" | "!=") {
            return true;
        }
        if let (Some(left), Some(right)) =
            (self.role(condition, "left"), self.role(condition, "right"))
        {
            for (value, other) in [(left, right), (right, left)] {
                if self.r.native_builtin(other, "nil") {
                    if (matches!(self.kind(value), "Index" | "Deref")
                        || self.kind(value) == "Selector"
                            && self.r.sources[value.file]
                                .descendants(value.node)
                                .any(|node| {
                                    matches!(
                                        self.r.sources[value.file].node(node).kind.as_str(),
                                        "Index" | "Deref"
                                    )
                                }))
                        && !self.r.sources[value.file]
                            .descendants(value.node)
                            .any(|node| {
                                matches!(
                                    self.r.sources[value.file].node(node).kind.as_str(),
                                    "Call" | "Run" | "Runtime"
                                )
                            })
                    {
                        if let Some(locations) = self.target_locations(state, frame, value, 0) {
                            let typ = self.typ(value, frame);
                            let mut entry = self.load_memory(state, &locations, &typ, value);
                            let desired = if yes == (op == "==") { NIL } else { NON_NIL };
                            entry.pointer_guarded = true;
                            entry.callable_guarded = true;
                            for flags in [&mut entry.callable, &mut entry.pointer] {
                                if *flags != 0 {
                                    if *flags & desired == 0 {
                                        return false;
                                    }
                                    *flags = desired;
                                }
                            }
                            // Refining an unknown index would assert the fact
                            // for every element. Only singleton cells refine.
                            if locations.len() == 1
                                && !locations.iter().any(|l| l.path.iter().any(|p| p == "[]"))
                            {
                                for location in locations {
                                    state.heap.insert(location, entry.clone());
                                }
                            } else {
                                self.gap(value, "nil guard has no single stable element location");
                            }
                        }
                        continue;
                    }
                    let Some((key, path)) = self.binding_path(value) else {
                        return true;
                    };
                    let slot = Location {
                        owner: Origin::Stack(key),
                        path: vec!["^".into()],
                    };
                    let mut root = if state.heap.contains_key(&slot) {
                        self.load_memory(
                            state,
                            &BTreeSet::from([slot.clone()]),
                            &Type::Unknown,
                            value,
                        )
                    } else {
                        state.env.get(&key).cloned().unwrap_or_default()
                    };
                    let desired = if yes == (op == "==") { NIL } else { NON_NIL };
                    if root.pointer != 0 && !path.is_empty() {
                        let locations = self
                            .locations(&root)
                            .into_iter()
                            .map(|mut l| {
                                l.path.extend(path.clone());
                                l
                            })
                            .collect::<BTreeSet<_>>();
                        let mut entry = self.load_memory(state, &locations, &Type::Unknown, value);
                        entry.pointer_guarded = true;
                        entry.callable_guarded = true;
                        for flags in [&mut entry.callable, &mut entry.pointer] {
                            if *flags != 0 {
                                if *flags & desired == 0 {
                                    return false;
                                }
                                *flags = desired;
                            }
                        }
                        for location in locations {
                            state.heap.insert(location, entry.clone());
                        }
                    } else {
                        let mut entry = Some(&mut root);
                        for field in &path {
                            entry = entry.and_then(|v| v.fields.get_mut(field));
                        }
                        if let Some(entry) = entry {
                            entry.pointer_guarded = true;
                            entry.callable_guarded = true;
                            for flags in [&mut entry.callable, &mut entry.pointer] {
                                if *flags != 0 {
                                    if *flags & desired == 0 {
                                        return false;
                                    }
                                    *flags = desired;
                                }
                            }
                        }
                        if state.heap.contains_key(&slot) {
                            state.heap.insert(slot, root.clone());
                        }
                        state.env.insert(key, root);
                    }
                }
            }
        }
        true
    }
    pub(super) fn statement(
        &mut self,
        mut state: State,
        frame: &mut Frame,
        at: Ref,
        tail: bool,
        depth: usize,
    ) -> Vec<Exit> {
        let normal = |state| {
            vec![Exit {
                state,
                control: Control::Next,
                values: vec![],
                at,
            }]
        };
        if state.stopped {
            return vec![Exit {
                state,
                control: Control::Stop,
                values: vec![],
                at,
            }];
        }
        if !self.step(at, frame, &state, depth) {
            return normal(state);
        }
        let kind = self.kind(at).to_string();
        match kind.as_str() {
            "Block" | "Case" => {
                let start = state.deferred.len();
                let children = if kind == "Case" {
                    self.group(at, "body")
                } else {
                    self.r.sources[at.file]
                        .node(at.node)
                        .children
                        .iter()
                        .map(|node| Ref { node: *node, ..at })
                        .collect()
                };
                let mut exits = normal(state);
                for (i, child) in children.iter().enumerate() {
                    let mut next = vec![];
                    for exit in exits {
                        if exit.control != Control::Next {
                            next.push(exit);
                        } else {
                            next.extend(self.statement(
                                exit.state,
                                frame,
                                *child,
                                tail && i + 1 == children.len(),
                                depth + 1,
                            ));
                        }
                    }
                    exits = joined(next);
                }
                for exit in &mut exits {
                    if exit.control == Control::Stop {
                        continue;
                    }
                    while exit.state.deferred.len() > start {
                        let (cleanup, _) = exit.state.deferred.pop().unwrap();
                        if self.kind(cleanup) == "Ident" {
                            let value = exit
                                .state
                                .env
                                .get(&self.symbol(cleanup))
                                .cloned()
                                .unwrap_or_default();
                            self.release(&mut exit.state, &value, cleanup, frame);
                        } else {
                            let actions = self.statement(
                                exit.state.clone(),
                                frame,
                                cleanup,
                                false,
                                depth + 1,
                            );
                            if let Some(action) = actions.first() {
                                exit.state = action.state.clone();
                            }
                        }
                    }
                    let locals = exit
                        .state
                        .life
                        .keys()
                        .filter(|origin| {
                            if let Origin::Stack(origin) = origin {
                                let source = &self.r.sources[origin.file];
                                source.ancestors(origin.node).find(|node| {
                                    matches!(source.node(*node).kind.as_str(), "Block" | "Case")
                                }) == Some(at.node)
                                    && origin.file == at.file
                            } else {
                                false
                            }
                        })
                        .cloned()
                        .collect::<Vec<_>>();
                    for local in locals {
                        exit.state.life.insert(local, DEAD);
                    }
                }
                exits
            }
            "Declaration" => {
                let names = self.group(at, "names");
                let expressions = self.group(at, "values");
                let mut values = vec![];
                for expression in expressions {
                    values.extend(self.values(&mut state, frame, expression, depth + 1));
                }
                let scoped = crate::scoped::names(&self.r.sources[at.file], at.node);
                for (i, name) in names.iter().enumerate() {
                    let typ = self.typ(*name, frame);
                    let mut value = values.get(i).cloned().unwrap_or_else(|| self.zero(&typ, 0));
                    if i < values.len()
                        && matches!(typ.storage_shape(), Type::BigInteger | Type::BigRational)
                    {
                        self.valid(&state, &value, *name, frame);
                        if !value.big_empty {
                            value = self.fresh(&mut state, *name, 0);
                        }
                    }
                    state.env.insert(self.symbol(*name), value);
                    if scoped.contains(&name.node) {
                        state.deferred.push((*name, Value::default()));
                    }
                }
                normal(state)
            }
            "Assignment" => {
                let mut values = vec![];
                for expression in self.group(at, "rhs") {
                    values.extend(self.values(&mut state, frame, expression, depth + 1));
                }
                let compound = self.r.sources[at.file].node(at.node).op != "=";
                let targets = self.group(at, "lhs");
                // Numeric lowering owns every RHS before releasing any LHS.
                // In particular a,b=b,a must clone both old values first.
                for (slot, (target, value)) in targets.iter().zip(values.iter_mut()).enumerate() {
                    if matches!(
                        self.typ(*target, frame).storage_shape(),
                        Type::BigInteger | Type::BigRational
                    ) {
                        self.valid(&state, value, at, frame);
                        // A zero RHS does not make a compound result zero:
                        // x += 0 still produces an independently owned x.
                        if compound || !value.big_empty {
                            *value = self.fresh(&mut state, at, slot);
                        }
                    }
                }
                for (target, value) in targets.into_iter().zip(values) {
                    let big = matches!(
                        self.typ(target, frame).storage_shape(),
                        Type::BigInteger | Type::BigRational
                    );
                    if big {
                        let old = self.expr(&mut state, frame, target, depth + 1);
                        self.release(&mut state, &old, at, frame);
                    }
                    if compound && !big {
                        let typ = self.typ(target, frame);
                        if self.reference_type(&typ, 0) {
                            self.gap(at,"compound arithmetic on reference-containing values needs a result ownership contract");
                        }
                        let old = self.expr(&mut state, frame, target, depth + 1);
                        self.valid(&state, &old, at, frame);
                    }
                    self.assign(&mut state, frame, target, value, depth + 1);
                }
                normal(state)
            }
            "Return" | "ExpressionStatement" => {
                let returning = kind == "Return" || tail;
                let expressions = if kind == "Return" {
                    self.group(at, "values")
                } else {
                    self.role(at, "expr").into_iter().collect()
                };
                let mut values = vec![];
                for expression in expressions {
                    values.extend(self.values(&mut state, frame, expression, depth + 1));
                }
                if kind == "Return" && values.is_empty() {
                    if let Some(signature) = self
                        .role(frame.procedure, "type")
                        .and_then(|s| self.role(s, "results"))
                    {
                        let children = self.r.sources[signature.file]
                            .node(signature.node)
                            .children
                            .iter()
                            .copied()
                            .collect::<Vec<_>>();
                        for field in children {
                            for name in self.group(
                                Ref {
                                    node: field,
                                    ..signature
                                },
                                "names",
                            ) {
                                values.push(
                                    state
                                        .env
                                        .get(&self.symbol(name))
                                        .cloned()
                                        .unwrap_or_default(),
                                );
                            }
                        }
                    }
                }
                if returning {
                    if let Some(signature) = self.role(frame.procedure, "type") {
                        let results = self.r.fields(signature, "results");
                        for (i, value) in values.iter_mut().enumerate() {
                            let typ = results
                                .get(i)
                                .and_then(|(_, typ)| *typ)
                                .map(|r| self.r.specialized_type(r, &frame.bindings))
                                .unwrap_or(Type::Unknown);
                            if matches!(typ.storage_shape(), Type::BigInteger | Type::BigRational) {
                                self.valid(&state, value, at, frame);
                                if !value.big_empty {
                                    *value = self.fresh(&mut state, at, i);
                                }
                            }
                        }
                    }
                    if frame.uncertain != 0 {
                        for value in &mut values {
                            value.unknown = true;
                        }
                    }
                    for value in &values {
                        self.valid(&state, value, at, frame);
                    }
                }
                let control = if state.stopped {
                    Control::Stop
                } else if returning {
                    Control::Return
                } else {
                    Control::Next
                };
                vec![Exit {
                    state,
                    control,
                    values: if returning { values } else { vec![] },
                    at,
                }]
            }
            "Defer" => {
                if let Some(stmt) = self.role(at, "stmt") {
                    state.deferred.push((stmt, Value::default()));
                }
                normal(state)
            }
            "If" | "When" => {
                if let Some(init) = self.role(at, "init") {
                    if let Some(exit) = self
                        .statement(state.clone(), frame, init, false, depth + 1)
                        .first()
                    {
                        state = exit.state.clone();
                    }
                }
                let condition = self.role(at, "cond");
                if let Some(condition) = condition {
                    self.expr(&mut state, frame, condition, depth + 1);
                }
                let selected =
                    condition.and_then(|cond| self.r.context_condition(cond, &frame.bindings));
                if kind == "When" && selected.is_none() {
                    self.gap(at, "compile-time branch is not yet selected");
                    frame.uncertain += 1;
                }
                let mut exits = vec![];
                for (yes, role) in [(true, "body"), (false, "else")] {
                    if selected.is_some_and(|selected| selected != yes) {
                        continue;
                    }
                    let mut branch = state.clone();
                    if condition
                        .is_some_and(|condition| !self.refine(&mut branch, condition, yes, frame))
                    {
                        continue;
                    }
                    if let Some(body) = self.role(at, role) {
                        exits.extend(self.statement(branch, frame, body, tail, depth + 1));
                    } else {
                        exits.extend(normal(branch));
                    }
                }
                if kind == "When" && selected.is_none() {
                    frame.uncertain -= 1;
                }
                if let Some(first) = exits.first() {
                    if exits
                        .iter()
                        .any(|exit| exit.state.deferred != first.state.deferred)
                    {
                        self.gap(
                            at,
                            "conditional defer registration needs path-dependent cleanup facts",
                        );
                    }
                }
                joined(exits)
            }
            "For" | "Range" => {
                // The range source is evaluated once below, including its
                // helper effects. Replaying it would invent repeated cleanup.
                for role in ["init", "cond"] {
                    if let Some(expr) = self.role(at, role) {
                        if self.kind(expr) == "Declaration" {
                            if let Some(exit) = self
                                .statement(state.clone(), frame, expr, false, depth + 1)
                                .first()
                            {
                                state = exit.state.clone();
                            }
                        } else {
                            self.expr(&mut state, frame, expr, depth + 1);
                        }
                    }
                }
                if let Some(expr) = self.role(at, "expr") {
                    let value = self.expr(&mut state, frame, expr, depth + 1);
                    self.valid(&state, &value, at, frame);
                    let item = value.fields.get("[]").cloned().unwrap_or(value);
                    for (i, name) in self.group(at, "names").into_iter().enumerate() {
                        state.env.insert(
                            self.symbol(name),
                            if i == 0 {
                                item.clone()
                            } else {
                                Value::default()
                            },
                        );
                    }
                }
                let initial = state.clone();
                let mut back = state;
                let mut outward = vec![];
                let mut stable = false;
                for _ in 0..4 {
                    let old = back.clone();
                    if let Some(body) = self.role(at, "body") {
                        for exit in self.statement(back.clone(), frame, body, false, depth + 1) {
                            match exit.control {
                                Control::Next | Control::Continue => back.join(&exit.state),
                                Control::Break => outward.extend(normal(exit.state)),
                                _ => outward.push(exit),
                            }
                        }
                    }
                    if let Some(post) = self.role(at, "post") {
                        if let Some(exit) = self
                            .statement(back.clone(), frame, post, false, depth + 1)
                            .first()
                        {
                            back.join(&exit.state);
                        }
                    }
                    back.join(&initial);
                    if back == old {
                        stable = true;
                        break;
                    }
                }
                if !stable {
                    self.gap(at, "loop ownership state did not converge in four passes");
                }
                outward.extend(normal(back));
                joined(outward)
            }
            "Switch" | "CompileSwitch" | "TypeSwitch" => {
                self.switch(state, frame, at, tail, depth + 1)
            }
            "Branch" => vec![Exit {
                state,
                values: vec![],
                at,
                control: match self.r.sources[at.file].node(at.node).op.as_str() {
                    "break" => Control::Break,
                    "continue" => Control::Continue,
                    "fallthrough" => Control::Fallthrough,
                    _ => {
                        self.gap(at, "branch transfer is unresolved");
                        Control::Stop
                    }
                },
            }],
            "Other"
                if matches!(
                    self.text(at).trim().trim_end_matches(';').trim(),
                    "break" | "continue" | "fallthrough"
                ) =>
            {
                let control = if self.text(at).trim().starts_with("break") {
                    Control::Break
                } else if self.text(at).trim().starts_with("continue") {
                    Control::Continue
                } else {
                    Control::Fallthrough
                };
                vec![Exit {
                    state,
                    control,
                    values: vec![],
                    at,
                }]
            }
            "Empty" | "Using" => normal(state),
            _ => {
                self.gap(
                    at,
                    &format!("{kind} statements are outside the initial flow model"),
                );
                normal(state)
            }
        }
    }
}
