use super::*;

pub(super) fn joined(exits: Vec<Exit>) -> Vec<Exit> {
    join_results(exits, &[])
}

// Keep at most two alternatives for a given continuation. This matters when
// merging their result slots would pair one arm's owner with the other arm's
// cleanup. All paths still undergo normal statement, defer and return checks.
pub(super) fn join_results(exits: Vec<Exit>, names: &[Option<Ref>]) -> Vec<Exit> {
    if exits.len() < 2 {
        return exits;
    }
    let mut result: Vec<Exit> = vec![];
    for exit in exits {
        // A return site carries both its selected result and the cleanup
        // registrations it actually reached. Preserve that association until
        // the procedure has unwound and checked the caller-visible values.
        let mut alternatives = result.iter_mut().filter(|e| e.control == exit.control
            && (exit.control != Control::Return ||
                (e.at == exit.at && e.state.deferred == exit.state.deferred)));
        let existing = alternatives.next().and_then(|first| {
            if !matches!(exit.control, Control::Next | Control::Return)
                || !(different_released_results(&first.state, &exit.state, names)
                    || different_growth_obligations(&first.state, &exit.state)
                    || different_surviving_owners(&first.state, &exit.state)
                    || (exit.control == Control::Next
                        && first.state.branch_value != exit.state.branch_value))
            {
                Some(first)
            } else {
                // Once both slots are occupied, widen the second one with
                // every additional alternative. Never discard a path.
                alternatives.next()
            }
        });
        if let Some(existing) = existing {
            existing.values.resize(
                existing.values.len().max(exit.values.len()),
                Value::default(),
            );
            existing.state.join_values(&exit.state, &mut existing.values, &exit.values);
        } else {
            result.push(exit);
        }
    }
    result
}

// Growth transfers a named header's cleanup obligation. Keep this
// correlation through the return, even after a shared delete. Otherwise
// a possibly live *old alias* on the growing arm could be mistaken for
// an outstanding owner from the arm on which the header never changed.
fn different_growth_obligations(left: &State, right: &State) -> bool {
    let changed = |before: &State, after: &State| {
        before.named_owners.keys().any(|owner| {
            after.life.get(owner) == Some(&(LIVE | DEAD))
                && !after.named_owners.contains_key(owner)
        })
    };
    !left.named_owners.is_empty() && !right.named_owners.is_empty()
        && (changed(left, right) || changed(right, left))
}

// A shared cleanup can select the one whole owner that survived its arm.
// Keep the two states separate instead of using a read proof for deletion.
// This only decides when to widen. Every cleanup still needs its usual proof.
fn different_surviving_owners(left: &State, right: &State) -> bool {
    if left.releases.is_empty() && right.releases.is_empty() {
        return false;
    }
    // An arm may also release the old allocation and replace it with a
    // fresh allocation that never existed on the other arm. Absence is
    // used only to postpone a join, never as proof of death or liveness.
    let separate = |a: &Value, b: &Value| {
        let (Some(a @ Origin::Owned(..)), Some(b @ Origin::Owned(..))) =
            (a.exact_backing(), b.exact_backing()) else { return false; };
        if a == b || left.life.get(a) != Some(&LIVE) || right.life.get(b) != Some(&LIVE) {
            return false;
        }
        matches!((right.life.get(a).copied(), left.life.get(b).copied()),
            (Some(DEAD), Some(DEAD) | None) | (None, Some(DEAD)))
    };
    left.env.iter().any(|(key, a)| right.env.get(key).is_some_and(|b| separate(a, b)))
    || left.heap.iter().any(|(key, a)| matches!(key.owner, Origin::Stack(_))
        && key.path == ["^"] && right.heap.get(key).is_some_and(|b| separate(a, b)))
}

fn different_released_results(left: &State, right: &State, names: &[Option<Ref>]) -> bool {
    if left.releases.is_empty() && right.releases.is_empty() {
        return false;
    }
    // Keep placement and lifetime correlated when one arm stores a row and
    // the other releases it. The same two-alternative budget applies.
    for (placed, other) in [(left, right), (right, left)] {
        if placed.has_array_owners && !other.releases.is_empty()
            && placed.heap.values().any(|v| v.array_owners.iter().any(|o|
                !placed.releases.contains_key(o) && other.releases.contains_key(o))) {
            return true;
        }
    }
    names.iter().flatten().any(|name| {
        // Taking the address of a named result materializes its stack slot.
        let slot = (!left.heap.is_empty() || !right.heap.is_empty()).then(|| Location {
            owner: Origin::Stack(*name),
            path: vec!["^".into()],
        });
        let a = slot.as_ref().and_then(|key| left.heap.get(key)).or_else(|| left.env.get(name));
        let b = slot.as_ref().and_then(|key| right.heap.get(key)).or_else(|| right.env.get(name));
        let (Some(a), Some(b)) = (a, b) else { return false; };
        a.refs != b.refs && a.refs.union(&b.refs).any(|origin|
            left.releases.contains_key(origin) || right.releases.contains_key(origin))
    })
}

impl Check<'_, '_> {
    fn range_integer(&self, state: &State, at: Ref, frame: &Frame) -> Option<i128> {
        if let Some(Constant::Integer(n)) = self.r.constant_value(at, &frame.bindings, None) {
            return Some(n);
        }
        // A local int with one literal initializer and no other uses
        // cannot be mutated before or during the loop. Do not infer this
        // from the initial value of a mutable or aliased range endpoint.
        if self.kind(at) != "Ident" || !state.env.contains_key(&self.symbol(at)) {
            return None;
        }
        let sym = &self.r.symbols[self.r.symbol(at)?];
        if sym.parameter || sym.result || sym.projection.is_some() || sym.annotation.is_some()
            || sym.reference.file != at.file || frame.procedure.file != at.file
            || self.kind(sym.reference) != "Declaration" {
            return None;
        }
        let src = &self.r.sources[at.file];
        let value = sym.value?;
        if src.node(value).kind != "Literal" || src.group(sym.reference.node, "names").len() != 1 {
            return None;
        }
        let n = src.text(value).parse::<u16>().ok()?;
        if src.descendants(frame.procedure.node).any(|node| {
            node != sym.name_node && node != at.node && src.node(node).kind == "Ident"
                && src.node(node).name == src.node(sym.name_node).name
        }) {
            return None;
        }
        Some(i128::from(n))
    }

    // A test on an exact induction variable may make an entire guard
    // constant. Only inspect direct comparisons to small integer literals.
    // The caller already checked the effects of evaluating the condition.
    fn range_condition(&self, state: &State, at: Ref) -> Option<bool> {
        if state.range_indices.is_empty() || self.kind(at) != "Binary" {
            return None;
        }
        let compare = |expr| {
            if self.kind(expr) != "Binary" { return None; }
            let left = self.role(expr, "left")?;
            let right = self.role(expr, "right")?;
            if self.kind(left) != "Ident" || self.kind(right) != "Literal" { return None; }
            let n = *state.range_indices.get(&self.symbol(left))?;
            let literal = self.text(right).parse::<u16>().ok()?;
            match self.r.sources[expr.file].node(expr.node).op.as_str() {
                "==" => Some(n == i128::from(literal)),
                "!=" => Some(n != i128::from(literal)),
                _ => None,
            }
        };
        match self.r.sources[at.file].node(at.node).op.as_str() {
            "&&" | "||" => {
                let rhs = compare(self.role(at, "right")?)?;
                (rhs == (self.r.sources[at.file].node(at.node).op == "||")).then_some(rhs)
            }
            _ => compare(at),
        }
    }

    // Keep the two possible values of one stable Boolean input apart. Only
    // qualify direct tests of the same formal, never repeated calls, locals,
    // mutable places or names selected through a projection. Any other use
    // (including taking its address) disqualifies this optimization.
    fn repeated_input(&self, body: Ref, params: &[Ref], types: &[Type]) -> Option<Ref> {
        let param = params.iter().zip(types).find_map(|(&p, ty)| {
            matches!(ty, Type::Scalar { name, .. } if name == "bool").then_some(p)
        })?;
        let id = self.r.symbol(param)?;
        let sym = &self.r.symbols[id];
        if !sym.parameter || sym.result || sym.projection.is_some() || sym.name_node != param.node {
            return None;
        }
        let src = &self.r.sources[body.file];
        let mut tests = 0;
        for node in src.descendants(body.node) {
            let token = src.node(node);
            if token.kind != "Ident" || token.name != src.node(param.node).name {
                continue;
            }
            let mut cond = node;
            let mut parent = token.parent?;
            if src.node(parent).kind == "Unary" && src.node(parent).op == "!" {
                cond = parent;
                parent = src.node(parent).parent?;
            }
            if src.node(parent).kind != "If" || src.role(parent, "cond") != Some(cond)
                || self.r.symbol(Ref { node, ..body }) != Some(id)
            {
                return None;
            }
            tests += 1;
        }
        (tests > 1).then_some(param)
    }

    fn branch_control(&mut self, at: Ref) -> Control {
        let source = &self.r.sources[at.file];
        let op = source.node(at.node).op.as_str();
        if op == "fallthrough" {
            return Control::Fallthrough;
        }
        let label = self.role(at, "label").map(|label| self.text(label));
        for parent in source.ancestors(at.node) {
            let kind = source.node(parent).kind.as_str();
            if kind == "Procedure" {
                break;
            }
            let loop_target = matches!(kind, "For" | "Range");
            let target = Ref { node: parent, ..at };
            let matches_label = label.is_none_or(|expected|
                self.role(target, "label").is_some_and(|l| self.text(l) == expected));
            if !matches_label {
                continue;
            }
            if op == "continue" && loop_target {
                return Control::Continue(target);
            }
            if op == "break" && (loop_target || matches!(kind, "Switch" | "CompileSwitch" | "TypeSwitch")
                || label.is_some() && matches!(kind, "Block" | "If")) {
                return Control::Break(target);
            }
        }
        self.gap(at, "branch target cannot be resolved within this procedure");
        Control::Stop
    }

    // Odin returns the last status and preserves the current named results
    // on failure. Both edges see the effects of evaluating the operand once.
    fn split_or_return(&mut self, state: &mut State, frame: &mut Frame, at: Ref,
                             depth: usize) -> Option<(Vec<Value>, Exit)> {
        let call = crate::fallbacks::unparen(self.r, self.role(at, "expr")?);
        if self.kind(call) != "Call" { return None; }
        let sig = self.role(frame.procedure, "type")?;
        let last = frame.result_names.len().checked_sub(1)?;
        let mut success = self.values(state, frame, call, depth + 1);
        let status = success.pop().unwrap_or_default();
        let destination = self.declared_result_type(sig, last, &frame.bindings);
        let source = self.r.specialized_result(call, success.len(), &frame.bindings);
        if !destination.resolved() || destination.defaulted() != source.defaulted() {
            self.gap(at, "or_return needs a resolved, matching result status");
        }
        let mut failure = state.clone();
        let mut values = vec![];
        for (index, name) in frame.result_names.clone().into_iter().enumerate() {
            let value = if index == last {
                if let Some(name) = name {
                    self.assign(&mut failure, frame, name, status.clone(), depth + 1);
                }
                status.clone()
            } else if let Some(name) = name {
                self.expr(&mut failure, frame, name, depth + 1)
            } else {
                let typ = self.declared_result_type(sig, index, &frame.bindings);
                self.zero(&typ, 0)
            };
            values.push(value);
        }
        let control = if failure.stopped { Control::Stop } else { Control::Return };
        Some((success, Exit { state: failure, control, values, at }))
    }

    // A whole RHS can exit before the destination is written. Keep that
    // state, with the old named results, apart from the successful assignment.
    fn rhs_values(&mut self, state: &mut State, frame: &mut Frame, expressions: &[Ref],
                  depth: usize) -> (Vec<Value>, Vec<Exit>) {
        if let [expr] = expressions {
            let expr = crate::fallbacks::unparen(self.r, *expr);
            if self.kind(expr) == "OrReturn" {
                if let Some((values, failure)) = self.split_or_return(state, frame, expr, depth) {
                    return (values, vec![failure]);
                }
            }
        }
        let values = expressions.iter().flat_map(|expr| self.values(state, frame, *expr, depth)).collect();
        (values, vec![])
    }

    pub(super) fn after_init(&mut self, state: State, frame: &mut Frame, at: Ref,
                             depth: usize) -> (Option<State>, Vec<Exit>) {
        let Some(init) = self.role(at, "init") else { return (Some(state), vec![]); };
        let mut active: Option<State> = None;
        let mut exits = vec![];
        for exit in self.statement(state, frame, init, false, depth + 1) {
            if exit.control == Control::Next {
                if let Some(prior) = &mut active { prior.join(&exit.state); }
                else { active = Some(exit.state); }
            } else {
                exits.push(exit);
            }
        }
        (active, exits)
    }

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
        depth: usize,
    ) -> Summary {
        let key = (procedure, bindings.clone(), entry.clone());
        if let Some(summary) = self.summaries.get(&key) {
            crate::profile::count("fn_safety.summary_hits", 1);
            return summary.clone();
        }
        // Keep ordinary shallow proofs cheap, and collapse a deep reference-free
        // suffix iteratively before recursive analysis can exhaust its stack.
        if self.active.len() >= 8 && self.scalar_graph(procedure, &bindings) {
            let count = self
                .role(procedure, "type")
                .map(|s| self.r.fields(s, "results").len())
                .unwrap_or(0);
            let summary = Summary {
                results: vec![Value::default(); count],
                complete: true,
                ..Summary::default()
            };
            self.summaries.insert(key, summary.clone());
            return summary;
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
            branch_input: None,
            bindings,
            result_names: vec![],
            steps: 0,
            initial_generation: self.generation,
            truncated: false,
            uncertain: 0,
            reads: BTreeSet::new(),
            conflicts: BTreeSet::new(),
            pointer_preconditions: BTreeSet::new(),
            pointer_conditions: BTreeSet::new(),
            callback_conditions: BTreeSet::new(),
            invoked_callbacks: BTreeSet::new(),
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
        self.entry_defaults.push(
            if self.r.sources[procedure.file].node(procedure.node).data["pure"] == true {
                NIL | NON_NIL
            } else {
                NON_NIL
            },
        );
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
        let mut input_types = Vec::with_capacity(parameters.len());
        for (i, name) in parameters.iter().enumerate() {
            let typ = fields
                .get(i)
                .and_then(|(_, typ)| *typ)
                .map(|at| self.r.specialized_type(at, &frame.bindings))
                .unwrap_or_else(|| self.typ(*name, &frame));
            self.checked_shape(&typ, *name, 0);
            let value = self.input(&typ, i, 0);
            let mut origins = BTreeSet::new();
            value.origins(&mut origins);
            for origin in origins {
                state.life.insert(origin, LIVE);
            }
            state.env.insert(self.symbol(*name), value);
            input_types.push(typ);
        }
        if let Some(body) = self.role(procedure, "body") {
            frame.branch_input = self.repeated_input(body, &parameters, &input_types);
        }
        self.input_types.push(input_types);
        if let Some(results) = self.role(signature, "results") {
            for (_, annotation) in self.r.fields(signature, "results") {
                if let Some(annotation) = annotation {
                    let typ = self.r.specialized_type(annotation, &frame.bindings);
                    self.checked_shape(&typ, annotation, 0);
                }
            }
            let children = self.r.sources[results.file]
                .node(results.node)
                .children
                .iter()
                .copied()
                .collect::<Vec<_>>();
            for field in children {
                let field = Ref { node: field, ..results };
                if self.kind(field) != "Field" { continue; }
                let names = self.group(field, "names");
                if names.is_empty() { frame.result_names.push(None); }
                for name in names {
                    // The frontend represents an unnamed result using a
                    // synthetic `_` name whose span overlaps its type.
                    if self.r.sources[name.file]
                        .names
                        .get(self.r.sources[name.file].node(name.node).name)
                        == "_"
                    {
                        frame.result_names.push(None);
                        continue;
                    }
                    frame.result_names.push(Some(name));
                    let typ = self.typ(name, &frame);
                    self.checked_shape(&typ, name, 0);
                    let value = if let Some(default) = self.role(field, "default") {
                        if self.group(field, "names").len() != 1 {
                            self.gap(
                                default,
                                "multiple named result defaults need an evaluation-order contract",
                            );
                        }
                        self.expr(&mut state, &mut frame, default, 0)
                    } else {
                        self.zero(&typ, 0)
                    };
                    self.bind_owners(&mut state, &frame, name, &value);
                    state.env.insert(self.symbol(name), value);
                }
            }
        }
        let pure = self.r.sources[procedure.file].node(procedure.node).data["pure"] == true;
        let body = self.role(procedure, "body");
        let exits = if let Some(body) = body {
            self.statement(state, &mut frame, body, pure, depth)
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
            .map(|e| e.state.definitely_written.clone())
            .reduce(|a, b| a.intersection(&b).cloned().collect())
            .unwrap_or_default();
        let mut prior_result_life = BTreeMap::new();
        let mut prior_result = false;
        let promoted = frame.result_names.iter().any(Option::is_some) && self.r.promotes_results(signature);
        let single_exit_body = body.filter(|_| exits.len() == 1);
        for mut exit in exits {
            if exit.control == Control::Stop {
                continue;
            }
            if prior_result {
                summary.grown_inputs.retain(|old, new| exit.state.grown_inputs.get(old) == Some(new));
            } else {
                summary.grown_inputs = exit.state.grown_inputs.clone();
            }
            if promoted && exit.control == Control::Return {
                // Owned fn results are promoted after user defers. An ordinary
                // helper can also execute natively, where Odin snapshots the
                // return value before running those same defers.
                for (value, name) in exit.values.iter_mut().zip(frame.result_names.clone()) {
                    if let Some(name) = name {
                        let final_value = self.expr(&mut exit.state, &mut frame, name, depth + 1);
                        if pure { *value = final_value; } else { value.join(&final_value); }
                    }
                }
            }
            for (origin, life) in &mut exit.state.life {
                if pure && self.promoted_default_literal(origin) {
                    continue;
                }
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
            for (index, value) in exit.values.iter().enumerate() {
                let mut origins = BTreeSet::new();
                value.origins(&mut origins);
                if origins.iter().any(|origin| {
                    matches!(origin, Origin::Stack(_))
                        && exit
                            .state
                            .life
                            .get(origin)
                            .is_some_and(|life| life & DEAD != 0)
                }) {
                    self.issue(exit.at,None,&frame,"cannot return borrowed storage from a local value; allocate an explicit owned clone");
                }
                self.check_live(&exit.state, value, exit.at, &mut frame, StorageUse::Return(index));
            }
            summary.results.resize(
                summary.results.len().max(exit.values.len()),
                Value::default(),
            );
            let mut transferred = BTreeSet::new();
            for (index, (out, value)) in summary.results.iter_mut().zip(exit.values).enumerate() {
                let value = self.snapshot(&exit.state, &value, exit.at, &mut BTreeSet::new(), 0);
                self.check_live(&exit.state, &value, exit.at, &mut frame, StorageUse::Return(index));
                if !exit.state.named_owners.is_empty() {
                    value.owned_origins(&mut transferred, true);
                }
                if !prior_result {
                    *out = value;
                } else if !pure {
                    out.join_alternatives(&value, &prior_result_life, &exit.state.life);
                } else { out.join(&value); }
            }
            for (owner, name) in &exit.state.named_owners {
                if exit.state.life.get(owner).is_some_and(|life| life & LIVE != 0)
                    && !transferred.contains(owner) {
                    // A skipped step can be the owner's deferred cleanup. In
                    // strict mode the stop already has a fatal issue or gap.
                    // Other modes can filter that diagnostic, so retain the
                    // independent requirement to establish named cleanup.
                    if !frame.truncated || self.mode != Mode::Strict {
                        self.missing_cleanup(*name, owner, exit.at, single_exit_body, frame.truncated);
                    }
                }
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
                    summary.graph.entry(location.clone())
                        .and_modify(|previous| previous.join_alternatives(value, &prior_result_life, &exit.state.life))
                        .or_insert_with(|| value.clone());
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
                    summary.writes.entry(location.clone())
                        .and_modify(|previous| previous.join_alternatives(&value, &prior_result_life, &exit.state.life))
                        .or_insert(value);
                }
            }
            prior_result = true;
            if !pure {
                for (origin, life) in &exit.state.life {
                    *prior_result_life.entry(origin.clone()).or_default() |= life;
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
        summary.pointer_preconditions = frame.pointer_preconditions;
        summary.pointer_conditions = frame.pointer_conditions;
        summary.callback_conditions = frame.callback_conditions;
        summary.invoked_callbacks = frame.invoked_callbacks;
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
        // Only export a replacement that actually reached a caller-visible
        // header on every normal exit. A local or overwritten copy cannot
        // discharge the incoming owner's cleanup.
        summary.grown_inputs.retain(|_, new| summary.definite_writes.iter().any(|location| {
            summary.writes.get(location).and_then(Value::exact_backing) == Some(new)
        }));
        if !pure {
            summary.project_local_ownership();
        }
        summary.complete = before == self.generation;
        self.entries.pop();
        self.entry_defaults.pop();
        self.input_types.pop();
        self.active.remove(&key);
        self.summaries.insert(key, summary.clone());
        summary
    }
    pub(super) fn bind_owners(&mut self, state: &mut State, frame: &Frame, target: Ref, value: &Value) {
        if (value.refs.is_empty() && value.fields.is_empty() && value.opaque.is_none()) || !self.roots.contains(&frame.procedure) {
            return;
        }
        let mut owners = BTreeSet::new();
        value.owned_origins(&mut owners, false);
        // A dynamic literal or an owned helper result can keep its elements in
        // heap cells rather than inline fields. A named aggregate owns those
        // explicitly constructed allocations, too.
        if !value.view && !state.heap.is_empty() && value.refs.iter().any(|owner|
            matches!(owner, Origin::Owned(..) | Origin::Stack(_)) &&
            state.heap.keys().any(|cell| &cell.owner == owner)) {
            self.snapshot(state, value, target, &mut BTreeSet::new(), 0)
                .owned_origins(&mut owners, false);
        }
        for owner in owners {
            if state.life.get(&owner).is_some_and(|life| life & LIVE != 0) {
                state.named_owners.entry(owner).or_insert(target);
            }
        }
    }

    fn missing_cleanup(&mut self, name: Ref, owner: &Origin, exit: Ref, single_exit_body: Option<Ref>, truncated: bool) {
        let message = if truncated {
            format!("fn ownership: analysis stopped before cleanup of named allocation '{}' could be verified. Check the function with --fn-safety=strict.", self.text(name))
        } else {
            format!("fn ownership: named allocation '{}' must be released or transferred on every normal exit. Use explicit cleanup, a scoped owner (~:= or ~:>), or return the owner.", self.text(name))
        };
        let key = (name, false, message.clone());
        if self.issues.contains_key(&key) { return; }
        let source = &self.r.sources[name.file];
        let mut error = Error::at(source, source.node(name.node).span, message);
        let diagnostic = &mut error.diagnostics[0];
        diagnostic["code"] = json!("thor/fn-owner-cleanup");
        let mut notes = vec![];
        let binding = source.node(name.node).parent;
        let name_line = source.position(source.node(name.node).span.start).0;
        if let Origin::Owned(site, _) | Origin::Opaque(site, _, _) = owner {
            let direct_initializer = site.file == name.file && binding.is_some_and(|stmt| {
                let (targets, values) = match source.node(stmt).kind.as_str() {
                    "Declaration" => ("names", "values"),
                    "Assignment" => ("lhs", "rhs"),
                    _ => return false,
                };
                source.group(stmt, targets) == [name.node] && source.group(stmt, values) == [site.node]
                    && source.position(source.node(site.node).span.end).0 == name_line
            });
            if *site != name && !direct_initializer {
                notes.push(crate::purediagnostics::note(self.r.sources, *site, "The owned storage originates here."));
            }
        }
        // A branch, intervening statement or distant return can identify the
        // path that missed cleanup. An adjacent unconditional tail cannot.
        let adjacent_tail = single_exit_body.is_some_and(|body| {
            body.file == name.file && exit.file == name.file
                && matches!(source.node(body.node).children.as_slice(), [.., previous, last]
                    if Some(*previous) == binding && *last == exit.node)
                && matches!(source.node(exit.node).kind.as_str(), "Return" | "ExpressionStatement")
                && source.position(source.node(exit.node).span.start).0 <= name_line + 1
        });
        if !truncated && !adjacent_tail {
            notes.push(crate::purediagnostics::note(self.r.sources, exit, "This exit can leave the named allocation outstanding."));
        }
        diagnostic["related"] = json!(notes);
        self.issues.insert(key, error.diagnostics.remove(0));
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
        if self.kind(target) == "Ident" {
            state.range_indices.remove(&self.symbol(target));
        }
        self.bind_owners(state, frame, target, &value);
        // On another branch an externally backed cell may still contain its
        // typed entry value. Preserve this lazily, at the first explicit store.
        if self.kind(target) == "Ident" && state.aliases.contains_key(&self.symbol(target)) {
            if let Some(locations) = self.target_locations(state, frame, target, depth + 1) {
                self.store_memory(state, frame, &locations, &value, target, true);
            }
        } else if self.kind(target) == "Ident"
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
                self.store_memory(state, frame, &BTreeSet::from([location]), &value, target, true);
            }
        } else if let Some(locations) = self.target_locations(state, frame, target, depth + 1) {
            self.store_memory(state, frame, &locations, &value, target, true);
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
                            if desired == NIL && entry.pointer != 0 {
                                // If a live allocation always supplies this pointer,
                                // a nil guard selects the branch where it was absent.
                                for owner in entry.refs.difference(&entry.conditional) {
                                    if state.life.get(owner) == Some(&(LIVE | ABSENT)) {
                                        state.life.insert(owner.clone(), ABSENT);
                                        for (child, parent) in &state.allocation_parents {
                                            if parent == owner {
                                                state.life.insert(child.clone(), ABSENT);
                                            }
                                        }
                                    }
                                }
                            }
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
        let mut exits = match kind.as_str() {
            "Block" | "Case" => {
                let start = state.deferred.len();
                let children = if kind == "Case" {
                    self.group(at, "body")
                } else {
                    self.r.sources[at.file]
                        .node(at.node)
                        .children
                        .iter()
                        .filter(|node| self.role(at, "label").is_none_or(|label| label.node != **node))
                        .map(|node| Ref { node: *node, ..at })
                        .collect()
                };
                let mut active = normal(state);
                let mut exits = vec![];
                for (i, child) in children.iter().enumerate() {
                    let mut next = vec![];
                    for path in active {
                        for exit in self.statement(path.state, frame, *child,
                            tail && i + 1 == children.len(), depth + 1) {
                            if exit.control == Control::Next {
                                next.push(exit);
                            } else {
                                exits.push(exit);
                            }
                        }
                    }
                    active = join_results(next, &frame.result_names);
                    if active.is_empty() { break; }
                }
                exits.extend(active);
                // Native when (and a declaration-form #switch) selects
                // statements in the enclosing scope, including their defers.
                if !crate::semantics::is_scope(&self.r.sources[at.file], at.node) {
                    return exits;
                }
                for exit in &mut exits {
                    if exit.control == Control::Stop {
                        continue;
                    }
                    while exit.state.deferred.len() > start {
                        let cleanup = exit.state.deferred.pop().unwrap();
                        if self.kind(cleanup) == "Ident" {
                            let value = self.expr(&mut exit.state, frame, cleanup, depth + 1);
                            self.release(&mut exit.state, &value, cleanup, frame);
                        } else {
                            let actions = self.statement(
                                exit.state.clone(),
                                frame,
                                cleanup,
                                false,
                                depth + 1,
                            );
                            let mut continuing =
                                actions.iter().filter(|a| a.control == Control::Next);
                            if let Some(first) = continuing.next() {
                                exit.state = first.state.clone();
                                for action in continuing {
                                    exit.state.join(&action.state);
                                }
                            } else {
                                exit.control = Control::Stop;
                                exit.state.stopped = true;
                                break;
                            }
                            if actions
                                .iter()
                                .any(|a| !matches!(a.control, Control::Next | Control::Stop))
                            {
                                self.gap(
                                    cleanup,
                                    "deferred control transfer has no verified cleanup contract",
                                );
                            }
                        }
                    }
                }
                exits
            }
            "Declaration" => {
                let names = self.group(at, "names");
                if !names.is_empty() && names.iter().all(|name| self.r.denotes_type(*name)) {
                    return normal(state);
                }
                let expressions = self.group(at, "values");
                let (values, mut exits) = self.rhs_values(&mut state, frame, &expressions, depth + 1);
                let scoped = crate::scoped::names(&self.r.sources[at.file], at.node);
                for (i, name) in names.iter().enumerate() {
                    if self.text(*name) == "_" {
                        continue;
                    }
                    let typ = self.typ(*name, frame);
                    if !self.r.denotes_type(*name) {
                        self.checked_shape(&typ, *name, 0);
                    }
                    let mut value = values.get(i).cloned().unwrap_or_else(|| self.zero(&typ, 0));
                    let expr = (expressions.len() == names.len()).then(|| expressions[i]);
                    self.union_value(&mut value, &typ, expr, *name, frame);
                    if i < values.len()
                        && matches!(typ.storage_shape(), Type::BigInteger | Type::BigRational)
                    {
                        self.valid(&state, &value, *name, frame);
                        if !value.big_empty {
                            value = self.fresh(&mut state, *name, 0);
                        }
                    }
                    let declaration = self.r.sources[at.file].node(at.node);
                    if declaration.mutable || declaration.immutable {
                        self.bind_owners(&mut state, frame, *name, &value);
                    } else {
                        value.make_static();
                    }
                    state.env.insert(self.symbol(*name), value);
                    if scoped.contains(&name.node) {
                        state.deferred.push(*name);
                    }
                }
                exits.extend(normal(state));
                exits
            }
            "Assignment" => {
                let expressions = self.group(at, "rhs");
                let (mut values, mut exits) = self.rhs_values(&mut state, frame, &expressions, depth + 1);
                let compound = self.r.sources[at.file].node(at.node).op != "=";
                let targets = self.group(at, "lhs");
                // Numeric lowering owns every RHS before releasing any LHS.
                // In particular a,b=b,a must clone both old values first.
                for (slot, (target, value)) in targets.iter().zip(values.iter_mut()).enumerate() {
                    let target_type = self.typ(*target, frame);
                    let expr = (expressions.len() == targets.len()).then(|| expressions[slot]);
                    self.union_value(value, &target_type, expr, *target, frame);
                    if matches!(
                        target_type.storage_shape(),
                        Type::BigInteger | Type::BigRational
                    ) {
                        self.valid(&state, value, at, frame);
                        // A zero RHS does not make a compound result zero:
                        // x += 0 still produces an independently owned x.
                        if compound || !value.big_empty {
                            if compound && self.private_accumulator(*target, frame.procedure) {
                                *value = Value {refs:BTreeSet::from([Origin::Owned(self.symbol(*target),0)]), ..Value::default()};
                            } else {
                                *value = self.fresh(&mut state, at, slot);
                            }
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
                        // A shallow aggregate copy still borrows its input's digits.
                        // The permission checker diagnoses this write. Creating a new
                        // owner here would diagnose cleanup for an illegal assignment.
                        if self.roots.contains(&frame.procedure)
                            && old.refs.iter().any(|origin| matches!(origin, Origin::Input(..)))
                            && self.kind(target) != "Ident"
                        {
                            continue;
                        }
                        self.release(&mut state, &old, at, frame);
                        if compound && self.private_accumulator(target, frame.procedure) {
                            state.life.insert(Origin::Owned(self.symbol(target),0),LIVE);
                        }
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
                exits.extend(normal(state));
                exits
            }
            "Return" | "ExpressionStatement" => {
                let returning = kind == "Return" || tail;
                let expressions = if kind == "Return" {
                    self.group(at, "values")
                } else {
                    self.role(at, "expr").into_iter().collect()
                };
                let (mut values, mut exits) = self.rhs_values(&mut state, frame, &expressions, depth + 1);
                // A bare return snapshots the actual slots without assigning
                // to them. This also observes writes through local slot aliases.
                if kind == "Return" && expressions.is_empty() {
                    for name in frame.result_names.clone() {
                        values.push(name.map(|name| self.expr(&mut state, frame, name, depth + 1))
                            .unwrap_or_default());
                    }
                } else if returning {
                    if let Some(signature) = self.role(frame.procedure, "type") {
                        let one_to_one = values.len() == expressions.len();
                        for (i, value) in values.iter_mut().enumerate() {
                            let typ = self.declared_result_type(signature, i, &frame.bindings);
                            self.union_value(value, &typ, one_to_one.then(|| expressions[i]), at, frame);
                            if matches!(typ.storage_shape(), Type::BigInteger | Type::BigRational) {
                                self.valid(&state, value, at, frame);
                                if !value.big_empty {
                                    for owner in value.refs.difference(&value.conditional) {
                                        state.named_owners.remove(owner);
                                    }
                                    *value = self.fresh(&mut state, at, i);
                                }
                            }
                            if frame.uncertain != 0 && (self.reference_type(&typ, 0)
                                || self.contains_callback(&typ, 0)) {
                                value.unknown = true;
                            }
                        }
                    }
                    for (name, value) in frame.result_names.clone().into_iter().zip(&values) {
                        if let Some(name) = name {
                            self.assign(&mut state, frame, name, value.clone(), depth + 1);
                        }
                    }
                    // Expression reads (including managed-number clones) have
                    // been checked. The exit checks the caller-visible backing
                    // after cleanup, which may replace a named result header.
                }
                let control = if state.stopped {
                    Control::Stop
                } else if returning {
                    Control::Return
                } else {
                    Control::Next
                };
                exits.push(Exit {
                    state,
                    control,
                    values: if returning { values } else { vec![] },
                    at,
                });
                exits
            }
            "Defer" => {
                if let Some(stmt) = self.role(at, "stmt") {
                    state.deferred.push(stmt);
                }
                normal(state)
            }
            "If" | "When" => {
                let (active, mut exits) = self.after_init(state, frame, at, depth);
                let Some(mut state) = active else { return exits; };
                let condition = self.role(at, "cond");
                if kind == "If" {
                    if let Some(condition) = condition {
                        self.expr(&mut state, frame, condition, depth + 1);
                    }
                }
                let selected = condition.and_then(|cond| {
                    self.r.context_condition(cond, &frame.bindings)
                        .or_else(|| if kind == "If" { self.range_condition(&state, cond) } else { None })
                });
                let polarity = frame.branch_input.and_then(|input| {
                    let cond = condition?;
                    let negated = self.kind(cond) == "Unary"
                        && self.r.sources[cond.file].node(cond.node).op == "!";
                    let test = if negated { self.role(cond, "expr")? } else { cond };
                    (kind == "If" && self.kind(test) == "Ident" && self.symbol(test) == input)
                        .then_some(!negated)
                });
                if kind == "When" && selected.is_none() {
                    frame.uncertain += 1;
                }
                for (yes, role) in [(true, "body"), (false, "else")] {
                    if selected.is_some_and(|selected| selected != yes) {
                        continue;
                    }
                    let mut branch = state.clone();
                    if let Some(positive) = polarity {
                        let value = yes == positive;
                        if branch.branch_value.is_some_and(|known| known != value) {
                            continue;
                        }
                        branch.branch_value = Some(value);
                    }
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
                    // A native predicate may be unavailable to Thor. A return
                    // from each branch has already been checked independently.
                    // Distinct continuing states could expose different bindings
                    // in Odin's enclosing scope, so keep those unresolved.
                    let mut continuing = exits.iter().filter(|e| !matches!(e.control, Control::Return | Control::Stop));
                    if let Some(first) = continuing.next() {
                        if continuing.any(|e|e.control!=first.control || e.state!=first.state) {
                            self.gap(at, "compile-time branch selection affects the continuing ownership state");
                        }
                    }
                }
                let mut continuing = exits.iter().filter(|exit| exit.control == Control::Next);
                if let Some(first) = continuing.next() {
                    if continuing.any(|exit| exit.state.deferred != first.state.deferred) {
                        self.gap(
                            at,
                            "conditional defer registration needs path-dependent cleanup facts",
                        );
                    }
                }
                join_results(exits, &frame.result_names)
            }
            "For" | "Range" => {
                let (active, mut outward) = self.after_init(state, frame, at, depth);
                let Some(mut state) = active else { return outward; };
                // A range descriptor is captured once, but its backing storage
                // and current element are read at each iteration.
                let range = self.role(at, "expr").map(|expr| {
                    let mut value = self.expr(&mut state, frame, expr, depth + 1);
                    let mut typ = self.typ(expr, frame);
                    if let Type::Pointer(inner) = typ.storage_shape() {
                        self.pointer_access(&state, &value, expr, frame);
                        if self.r.multipointer(expr, 0) != Some(false) {
                            self.gap(
                                expr,
                                "range over an unbounded pointer has no storage-extent proof",
                            );
                        }
                        if matches!(
                            inner.storage_shape(),
                            Type::Slice(_) | Type::Dynamic(_) | Type::String { .. }
                        ) {
                            let locations = self.locations(&value);
                            value = self.load_memory(&mut state, &locations, inner, expr);
                        }
                        typ = *inner.clone();
                    }
                    let by_reference = self
                        .group(at, "names")
                        .first()
                        .is_some_and(|name| self.kind(*name) == "Unary");
                    if (by_reference || (self.kind(expr) == "Ident" && matches!(typ.storage_shape(), Type::Array{..})))
                        && value.refs.is_empty() {
                        if self.kind(expr) != "Ident" {
                            self.gap(expr, "reference iteration needs a stable backing location");
                        }
                        value = self.local_address(&mut state, expr, at);
                    }
                    (expr, value, typ)
                });
                let condition = self.role(at, "cond");
                // Odin snapshots a slice value's length. A pointer/dynamic
                // header can change on a backedge, so it still needs the
                // fixed-point proof. Enumerate small reference-bearing ranges
                // to distinguish each element's owner, including on cleanup.
                let mut range_start = None;
                let count = range.as_ref().and_then(|(expr, value, typ)| {
                    if self.kind(*expr) == "Binary" && self.r.sources[expr.file].node(expr.node).op == "..<" {
                        let low = self.role(*expr, "left")?;
                        let high = self.role(*expr, "right")?;
                        if let (Some(low), Some(high)) = (
                            self.range_integer(&state, low, frame),
                            self.range_integer(&state, high, frame),
                        ) {
                            range_start = Some(low);
                            let length = usize::try_from(high.checked_sub(low)?.max(0)).ok()?;
                            return (length <= 64).then_some(length);
                        }
                        return None;
                    }
                    if matches!(self.typ(*expr, frame).storage_shape(), Type::Pointer(_))
                        || !typ.element().is_some_and(|t| self.reference_type(t, 0) || self.contains_callback(t, 0)) {
                        return None;
                    }
                    match typ.storage_shape() {
                        Type::Slice(_) => value.length,
                        Type::Array {length: Some(n), ..} => usize::try_from(*n).ok(),
                        _ => None,
                    }.filter(|n| *n <= 64)
                });
                let outer_exact = state.exact_range;
                state.exact_range = count.is_some();
                let initial = state.clone();
                let mut back = state;
                let mut stable = false;
                for iteration in 0..count.unwrap_or(4) {
                    let old = back.clone();
                    let mut head = back.clone();
                    if let Some(condition) = condition {
                        self.expr(&mut head, frame, condition, depth + 1);
                    }
                    if head.stopped {
                        break;
                    }
                    if let Some((expr, value, typ)) = &range {
                        let ordinal = count.map(|n| if self.r.sources[at.file].node(at.node).op == "reverse" {
                            n - 1 - iteration
                        } else { iteration });
                        let key = ordinal.map(|i| format!("[{i}]")).unwrap_or_else(|| "[]".into());
                        self.valid_head(&head, value, *expr, frame);
                        if typ.element().is_some()
                            || matches!(typ.storage_shape(), Type::String { .. })
                        {
                            self.check_bounds(*expr, frame);
                        }
                        let item = if let Some(elem) = typ.element() {
                            if !value.refs.is_empty() {
                                let locations = self.indexed(self.locations(value), &key);
                                self.load_memory(&mut head, &locations, elem, *expr)
                            } else if count.is_some() {
                                if let Some((site, slot, mut path)) = value.opaque.clone() {
                                    path.push(key.clone());
                                    self.owned_shape(&mut head, elem, site, slot, path, 0)
                                } else {
                                    value.fields.get(&key).or_else(|| value.fields.get("[]")).cloned().unwrap_or_else(|| self.zero(elem, 0))
                                }
                            } else {
                                heap::selected_element(value.fields.values(), &head).unwrap_or_default()
                            }
                        } else {
                            Value::default()
                        };
                        for (i, name) in self.group(at, "names").into_iter().enumerate() {
                            let symbol = self.symbol(name);
                            if self.kind(name) == "Ident" && !head.life.contains_key(&Origin::Stack(symbol)) {
                                if let Some(index) = ordinal.and_then(|j| match i {
                                    0 => range_start.and_then(|start| start.checked_add(j as i128)),
                                    1 => Some(j as i128),
                                    _ => None,
                                }) {
                                    head.range_indices.insert(symbol, index);
                                }
                            }
                            if i == 0 && self.kind(name) == "Unary" {
                                head.aliases
                                    .insert(symbol, self.indexed(self.locations(value), &key));
                            }
                            head.env.insert(
                                symbol,
                                if i == 0 {
                                    item.clone()
                                } else {
                                    Value::default()
                                },
                            );
                        }
                    }
                    let selected =
                        condition.and_then(|cond| self.r.context_condition(cond, &frame.bindings));
                    if count.is_none() && selected != Some(true) {
                        let mut no = head.clone();
                        if condition.is_none_or(|cond| self.refine(&mut no, cond, false, frame)) {
                            outward.extend(normal(no));
                        }
                    }
                    if selected == Some(false)
                        || condition.is_some_and(|cond| !self.refine(&mut head, cond, true, frame))
                    {
                        stable = true;
                        break;
                    }
                    let mut continuing = vec![];
                    if let Some(body) = self.role(at, "body") {
                        let comprehension = self.r.sources[at.file].node(at.node).data
                            ["comprehension"]
                            .as_u64()
                            .map(|node| Ref {
                                node: NodeId(node as usize),
                                ..at
                            });
                        let effects = if let Some(owner) = comprehension {
                            self.comprehension_item(head, frame, owner, depth + 1)
                        } else {
                            self.statement(head, frame, body, false, depth + 1)
                        };
                        for exit in effects {
                            match exit.control {
                                Control::Next => continuing.push(exit),
                                Control::Continue(target) if target == at => continuing.push(Exit{control:Control::Next,..exit}),
                                Control::Break(target) if target == at => outward.extend(normal(exit.state)),
                                _ => outward.push(exit),
                            }
                        }
                    }
                    if let Some(n) = count {
                        // The join may retain two states. Preserve both on the
                        // final exit. Earlier iterations have one loop head,
                        // which must include every continuing path.
                        if iteration + 1 == n {
                            outward.extend(continuing.into_iter().filter(|e| !e.state.stopped));
                            stable = true;
                            break;
                        }
                        let mut paths = continuing.into_iter();
                        if let Some(exit) = paths.next() {
                            back = exit.state;
                            for other in paths {
                                back.join(&other.state);
                            }
                            continue;
                        }
                        stable = true;
                        break;
                    }
                    for exit in joined(continuing) {
                        if let Some(post) = self.role(at, "post") {
                            for effect in self.statement(exit.state, frame, post, false, depth + 1) {
                                if effect.control == Control::Next {
                                    back.join(&effect.state);
                                } else {
                                    outward.push(effect);
                                }
                            }
                        } else {
                            back.join(&exit.state);
                        }
                    }
                    back.join(&initial);
                    if back == old {
                        stable = true;
                        break;
                    }
                }
                if count.is_some() {
                    if !stable && !back.stopped {outward.extend(normal(back));}
                } else if !stable {
                    self.gap(at, "loop ownership state did not converge in four passes");
                }
                if let Some((expr, value, _)) = &range {
                    if self.group(at, "names").first().is_some_and(|name| self.kind(*name) == "Ident") {
                        if let Some(site) = self.copied_sequence_site(*expr, value, frame) {
                            for exit in &mut outward { Self::finish_sequence_copy(&mut exit.state, site, value); }
                        }
                    }
                }
                for exit in &mut outward { exit.state.exact_range = outer_exact; }
                join_results(outward, &frame.result_names)
            }
            "Switch" | "CompileSwitch" | "TypeSwitch" => {
                self.switch(state, frame, at, tail, depth + 1)
            }
            "Branch" | "Other" if matches!(self.r.sources[at.file].node(at.node).op.as_str(),
                "break" | "continue" | "fallthrough") => vec![Exit {
                state,
                values: vec![],
                at,
                control: self.branch_control(at),
            }],
            "Using" => {
                for value in self.group(at, "values") {
                    let mut base = value;
                    while self.kind(base) == "Paren" {
                        let Some(inner) = self.role(base, "expr") else {
                            break;
                        };
                        base = inner;
                    }
                    let typ = self.typ(base, frame);
                    if self.kind(base) != "Ident" || matches!(typ.storage_shape(), Type::Pointer(_))
                    {
                        self.gap(
                            at,
                            "using needs a stable value-record binding for its field aliases",
                        );
                    }
                    self.expr(&mut state, frame, value, depth + 1);
                }
                normal(state)
            }
            "Empty" => normal(state),
            _ => {
                self.gap(
                    at,
                    &format!("{kind} statements are outside the initial flow model"),
                );
                normal(state)
            }
        };
        if matches!(
            kind.as_str(),
            "Block"
                | "Case"
                | "For"
                | "Range"
                | "If"
                | "When"
                | "Switch"
                | "CompileSwitch"
                | "TypeSwitch"
        ) {
            for exit in &mut exits {
                if exit.control == Control::Break(at) {
                    exit.control = Control::Next;
                }
                for (origin, life) in &mut exit.state.life {
                    let Origin::Stack(symbol) = origin else {
                        continue;
                    };
                    let source = &self.r.sources[symbol.file];
                    if symbol.file == at.file
                        && source
                            .ancestors(symbol.node)
                            .find(|node| crate::semantics::is_scope(source, *node))
                            == Some(at.node)
                    {
                        *life = DEAD;
                    }
                }
            }
        }
        exits
    }
}
