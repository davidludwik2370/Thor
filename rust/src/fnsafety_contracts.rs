//! Reviewed, bounded contracts for typed entries and compiler-owned results.
use super::*;

fn entry_path(path: &[String]) -> Vec<String> {
    path.iter()
        .map(|p| {
            if p.starts_with('[') {
                "[]".into()
            } else {
                p.clone()
            }
        })
        .collect()
}

pub(super) fn same_storage(a: &Origin, b: &Origin) -> bool {
    if a == b {
        return true;
    }
    match (a, b) {
        (Origin::Opaque(a, i, p), Origin::Opaque(b, j, q))
            if a == b && i == j && p.len() == q.len() =>
        {
            p.iter().zip(q).all(|(a, b)| {
                a == b || a == "[]" && b.starts_with('[') || b == "[]" && a.starts_with('[')
            })
        }
        _ => false,
    }
}

impl Check<'_, '_> {
    pub(super) fn nonzero_type(&mut self, typ: &Type, depth: usize) -> bool {
        if depth > 24 {
            return false;
        }
        match typ.storage_shape() {
            Type::Scalar { .. }
            | Type::Enum(_)
            | Type::Pointer(_)
            | Type::Function(..)
            | Type::Procedure(_)
            | Type::Slice(_)
            | Type::Dynamic(_)
            | Type::String { .. }
            | Type::BigInteger
            | Type::BigRational => true,
            Type::Array {
                length: Some(n),
                elem,
            }
            | Type::Vector {
                length: Some(n),
                elem,
            } => *n > 0 && self.nonzero_type(elem, depth + 1),
            Type::Struct(_) | Type::Record(..) | Type::Anonymous(_) => self
                .r
                .record_fields(typ)
                .iter()
                .any(|(_, t)| self.nonzero_type(t, depth + 1)),
            _ => false,
        }
    }

    pub(super) fn contract_arguments(
        &mut self,
        at: Ref,
        name: &str,
        args: &[Ref],
        values: &[Value],
    ) -> (Vec<Ref>, Vec<Value>) {
        let slots: &[&[&str]] = match name {
            "make" => &[&["T", "type"], &["len"], &["cap"]],
            "clone" | "new_clone" => &[&["a", "s", "data", "value", "x"]],
            "delete" => &[&["array", "str", "m", "data"]],
            "free" => &[&["ptr", "data"]],
            "copy" => &[&["dst"], &["src"]],
            "resize" => &[&["array", "a"], &["length", "len"]],
            "reserve" => &[&["array", "a"], &["capacity", "cap"]],
            "append" => &[&["array"]],
            _ => return (args.to_vec(), values.to_vec()),
        };
        let positional = args
            .iter()
            .enumerate()
            .filter(|(_, arg)| self.kind(**arg) != "FieldValue")
            .map(|(i, _)| i)
            .collect::<Vec<_>>();
        let mut indices = vec![];
        for (slot, names) in slots.iter().enumerate() {
            let named = args.iter().position(|arg| {
                self.argument_name(*arg)
                    .is_some_and(|field| names.contains(&self.text(field)))
            });
            if let Some(index) = named.or_else(|| positional.get(slot).copied()) {
                indices.push(index);
            }
        }
        if name == "append" {
            for (index, arg) in args.iter().enumerate() {
                if indices.contains(&index) {
                    continue;
                }
                if self.kind(*arg) == "FieldValue" {
                    if self.argument_name(*arg).is_some_and(|f| matches!(self.text(f), "arg" | "args")) {
                        indices.push(index);
                        continue;
                    }
                    if self.argument_name(*arg)
                        .is_some_and(|f| self.text(f) != "loc")
                    {
                        self.gap(
                            at,
                            "named variadic append needs an element-pack ownership contract",
                        );
                    }
                    continue;
                }
                indices.push(index);
            }
        }
        (
            indices.iter().map(|i| self.argument_value(args[*i])).collect(),
            indices.iter().map(|i| values[*i].clone()).collect(),
        )
    }

    pub(super) fn check_effect_aliases(
        &mut self,
        state: &State,
        inputs: &[Value],
        summary: &Summary,
        at: Ref,
    ) {
        if summary.writes.is_empty() {
            return;
        }
        fn visit(value: &Value, seen: &mut BTreeSet<Origin>) -> bool {
            let mut repeated = false;
            for origin in &value.refs {
                repeated |= !seen.insert(origin.clone());
            }
            for field in value.fields.values() {
                repeated |= visit(field, seen);
            }
            repeated
        }
        let mut seen = BTreeSet::new();
        for input in inputs {
            let data = self.snapshot(state, input, at, &mut BTreeSet::new(), 0);
            if visit(&data, &mut seen) {
                self.gap(at, "a helper's writes may alias another input path; the effect ordering is unproved");
                return;
            }
        }
    }

    pub(super) fn contains_callback(&mut self, typ: &Type, depth: usize) -> bool {
        if depth > 24 {
            return true;
        }
        match typ.storage_shape() {
            Type::Function(..) | Type::Procedure(_) => true,
            Type::Array { elem, .. } | Type::Fixed { elem, .. } | Type::Vector { elem, .. } => {
                self.contains_callback(elem, depth + 1)
            }
            Type::Struct(_) | Type::Record(..) | Type::Anonymous(_) => self
                .r
                .record_fields(typ)
                .into_iter()
                .any(|(_, typ)| self.contains_callback(&typ, depth + 1)),
            Type::Union(..) => self
                .r
                .union_variants(typ)
                .iter()
                .any(|typ| self.contains_callback(typ, depth + 1)),
            _ => false,
        }
    }

    pub(super) fn projected_type(
        &mut self,
        state: &State,
        owner: &Origin,
        path: &[String],
    ) -> Type {
        let (mut typ, prefix): (Type, &[String]) = match owner {
            Origin::Input(index, prefix) => (
                self.input_types.last().and_then(|types| types.get(*index)).cloned().unwrap_or(Type::Unknown),
                prefix,
            ),
            _ => (state.opaque_types.get(owner).cloned().unwrap_or(Type::Unknown), &[]),
        };
        for key in prefix.iter().chain(path) {
            if key.starts_with('@') {
                continue;
            }
            typ = if key == "^" || key.starts_with('[') {
                typ.element().cloned().unwrap_or(Type::Unknown)
            } else {
                self.r
                    .record_fields(&typ)
                    .into_iter()
                    .find(|(n, _)| n == key)
                    .map(|(_, t)| t)
                    .unwrap_or(Type::Unknown)
            };
        }
        typ
    }
    pub(super) fn constant_size(&mut self, at: Ref, frame: &Frame) -> Option<usize> {
        let at = self.argument_value(at);
        match self.r.constant_value(at, &frame.bindings, None) {
            Some(Constant::Integer(i)) => usize::try_from(i).ok(),
            _ => None,
        }
    }
    /// A fixed-capacity array owns its cells inline. Appending or shifting can
    /// change which element is selected, but cannot relocate its backing.
    pub(super) fn fixed_sequence_call(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        at: Ref,
        name: &str,
        args: &[Ref],
        inputs: &[Value],
    ) -> Option<Vec<Value>> {
        let header = args
            .iter()
            .position(|arg| {
                self.argument_name(*arg)
                    .is_some_and(|field| self.text(field) == "array")
            })
            .or_else(|| args.iter().position(|arg| self.kind(*arg) != "FieldValue"))?;
        let expression = self.argument_value(args[header]);
        let pointer_type = self.typ(expression, frame);
        let Type::Pointer(array) = pointer_type.storage_shape() else {
            return None;
        };
        let Type::Fixed { elem, .. } = array.storage_shape() else {
            return None;
        };
        let pointer = &inputs[header];
        if name == "clear" {
            // Odin accepts a nil header. For a live header it writes only
            // the length. Existing slice views still refer to the same cells.
            frame.pointer_conditions.extend(pointer.refs.iter()
                .filter(|origin| matches!(origin, Origin::Input(..))).cloned());
            if pointer.pointer != NIL {
                let mut live = pointer.clone();
                live.pointer_guarded = true;
                live.pointer = NON_NIL;
                self.pointer_access(state, &live, at, frame);
                let length = self.locations(pointer).into_iter().map(|mut cell| {
                    cell.path.push("<fixed-length>".into());
                    cell
                }).collect();
                self.store_memory(state, frame, &length, &Value::default(), at, false);
            }
            return Some(vec![]);
        }
        self.pointer_access(state, pointer, at, frame);
        let cells = self.indexed(self.locations(pointer), "[]");
        if name == "append" {
            for (index, (arg, input)) in args.iter().zip(inputs).enumerate() {
                if index == header {
                    continue;
                }
                let expr = self.argument_value(*arg);
                let item = if self.kind(expr) == "Unary"
                    && self.r.sources[expr.file].node(expr.node).op == "**"
                {
                    let operand = self.role(expr, "expr")?;
                    let typ = self.typ(operand, frame);
                    if !matches!(typ.storage_shape(), Type::Array { .. } | Type::Struct(_) | Type::Record(..) | Type::Anonymous(_))
                        || input.unknown || input.opaque.is_some() || !input.refs.is_empty()
                    {
                        self.gap(expr, "spread append needs a resolved inline array or record");
                        continue;
                    }
                    let mut joined = Value::default();
                    for item in input.fields.values() {
                        joined.join(item)
                    }
                    joined
                } else if self.argument_name(*arg)
                    .is_some_and(|field| self.text(field) == "args")
                    || self.r.sources[at.file]
                        .node(at.node)
                        .spans
                        .get("ellipsis")
                        .is_some_and(|span| {
                            self.r.sources[expr.file].node(expr.node).span.start >= span.end
                        })
                {
                    self.valid_head(state, input, at, frame);
                    let source = self.indexed(self.locations(input), "[]");
                    self.load_memory(state, &source, elem, at)
                } else {
                    input.clone()
                };
                self.valid(state, &item, at, frame);
                if cells.iter().any(|cell| matches!(cell.owner, Origin::Input(..))) {
                    let mut origins = BTreeSet::new();
                    item.origins(&mut origins);
                    if let Some(origin) = origins.iter().find(|owner| matches!(owner, Origin::Stack(site)
                        if crate::purediagnostics::procedure_owner(self.r.sources, *site) == Some(frame.procedure)))
                    {
                        self.issue(at, Some(origin), frame, "cannot store a reference to local stack storage through an input");
                    }
                }
                self.store_memory(state, frame, &cells, &item, at, false);
            }
            return Some(vec![Value::default()]);
        }
        let mut item = self.load_memory(state, &cells, elem, at);
        if name.starts_with("pop_front") {
            self.store_memory(state, frame, &cells, &item, at, false);
        }
        if name.ends_with("_safe") {
            item.join(&self.zero(elem, 0));
            Some(vec![item, Value::default()])
        } else {
            Some(vec![item])
        }
    }

    // A declaration name, selector member or named argument label is not a
    // lexical read. For uses, an unresolved identifier stays in the proof.
    fn may_use_binding(&self, at: Ref, binding: Ref) -> bool {
        let source = &self.r.sources[at.file];
        if let Some(parent) = source.node(at.node).parent {
            match source.node(parent).kind.as_str() {
                "Declaration" | "Field" if source.group(parent, "names").contains(&at.node) => return false,
                "Selector" if source.role(parent, "field") == Some(at.node) => return false,
                "FieldValue" if source.role(parent, "field") == Some(at.node)
                    && source.node(parent).parent.is_some_and(|p| source.node(p).kind == "Call") => return false,
                _ => {}
            }
        }
        self.r.symbol(at).is_none_or(|id| {
            let symbol = &self.r.symbols[id];
            symbol.reference.file == binding.file && symbol.name_node == binding.node
        })
    }

    // A zero-initialized local used only for native append and a direct
    // return or cleanup cannot have outstanding views during growth. Its backing can be
    // modeled by one logical owner even when several iterations relocate it.
    fn exclusive_append_local(&mut self, symbol: Ref, procedure: Ref) -> bool {
        if let Some(proof) = self.exclusive_append_locals.get(&symbol) { return *proof; }
        let source = &self.r.sources[procedure.file];
        let proof = (|| {
            if symbol.file != procedure.file { return false; }
            let Some(decl) = source.node(symbol.node).parent else { return false };
            let local = source.node(decl).kind == "Declaration" && source.group(decl, "values").is_empty();
            let named_result = source.role(procedure.node, "type").and_then(|sig| source.role(sig, "results"))
                .is_some_and(|results| source.node(decl).parent == Some(results))
                && source.role(decl, "default").is_none();
            if !(local || named_result) || source.group(decl, "names") != [symbol.node]
                || source.role(decl, "type").is_none() { return false; }
            let Some(body) = source.role(procedure.node,"body") else { return false };
            for node in source.descendants(body) {
                if node == symbol.node || source.node(node).kind != "Ident" || source.text(node) != source.text(symbol.node) { continue; }
                if !self.may_use_binding(Ref { node, ..procedure }, symbol) { continue; }
                let Some(parent) = source.node(node).parent else { return false };
                if source.ancestors(node).take_while(|p| *p != body).any(|p| source.node(p).kind == "Procedure") { return false; }
                if source.node(parent).kind == "Call" && source.group(parent,"args") == [node]
                    && crate::purity::builtin_call(self.r, Ref {node:parent, ..procedure}).as_deref() == Some("delete") { continue; }
                if source.ancestors(node).take_while(|p| *p != body).any(|p| source.node(p).kind == "Defer") { return false; }
                if source.node(parent).kind == "Return" && source.group(parent,"values") == [node] { continue; }
                if source.node(parent).kind != "Unary" || source.node(parent).op != "&" { return false; }
                let Some(call) = source.node(parent).parent else { return false };
                if source.node(call).kind != "Call" || source.group(call,"args").first() != Some(&parent)
                    || crate::purity::builtin_call(self.r, Ref{node:call,..procedure}).as_deref() != Some("append") { return false; }
            }
            true
        })();
        self.exclusive_append_locals.insert(symbol, proof);
        proof
    }
    /// Exact-number compound assignment replaces the digits. Reuse the
    /// binding's logical lifetime only when no use can retain its old digits.
    pub(super) fn private_accumulator(&mut self, target: Ref, procedure: Ref) -> bool {
        if self.kind(target) != "Ident" { return false; }
        let local = self.symbol(target);
        if let Some(known) = self.private_accumulators.get(&local) {return *known;}
        let source = &self.r.sources[procedure.file];
        let proven = (|| {
            if local.file != procedure.file {return Some(false);}
            let decl = source.node(local.node).parent?;
            let body = source.role(procedure.node,"body")?;
            if source.node(decl).kind != "Declaration" || source.group(decl,"names") != [local.node]
                || !source.is_descendant(decl,body) {return Some(false);}
            for node in source.descendants(body) {
                if node==local.node || source.node(node).kind!="Ident" || source.text(node)!=source.text(local.node) {continue;}
                if !self.may_use_binding(Ref { node, ..procedure }, local) { continue; }
                let parent=source.node(node).parent?;
                if source.ancestors(node).take_while(|n|*n!=body).any(|n|source.node(n).kind=="Procedure") {return Some(false);}
                match source.node(parent).kind.as_str() {
                    "Assignment" if source.group(parent,"lhs")==[node] && source.node(parent).op!="=" => {},
                    "Return" if source.group(parent,"values")==[node] => {},
                    "Call" if source.group(parent,"args")==[node]
                        && crate::purity::builtin_call(self.r,Ref{node:parent,..procedure}).as_deref()==Some("delete") => {},
                    _=> return Some(false),
                }
            }
            Some(true)
        })().unwrap_or(false);
        self.private_accumulators.insert(local,proven);
        proven
    }

    /// A value iteration or scalar spread copies the elements, and cannot
    /// retain the backing owner of an anonymous, freshly returned sequence.
    /// Never apply this to a proc result: the proc could also store an alias.
    pub(super) fn copied_sequence_site(&mut self, mut expr: Ref, value: &Value, frame: &Frame) -> Option<Ref> {
        if value.refs.is_empty() { return None; }
        while matches!(self.kind(expr), "Slice" | "Paren") {
            expr = self.role(expr, "expr")?;
        }
        if self.kind(expr) != "Call" || !value.refs.iter().all(|o| match o {
            Origin::Owned(site, _) | Origin::Opaque(site, _, _) => *site == expr,
            _ => false,
        }) { return None; }
        let typ = self.typ(expr, frame);
        let (Type::Slice(elem) | Type::Dynamic(elem)) = typ.storage_shape() else { return None };
        if self.reference_type(elem, 0) || self.contains_callback(elem, 0) { return None; }
        let callee = self.role(expr, "callee")?;
        (self.typ(callee, frame).pure_callable()
            || crate::purity::builtin_call(self.r, expr).as_deref() == Some("make")).then_some(expr)
    }

    pub(super) fn finish_sequence_copy(state: &mut State, site: Ref, value: &Value) {
        // Retire proof facts only. Runtime cleanup belongs to the fn's scratch
        // allocator. Keep dead or named owners visible to later diagnostics.
        if !value.refs.iter().all(|o| state.life.get(o) == Some(&LIVE) && !state.named_owners.contains_key(o)) {
            return;
        }
        for owner in &value.refs {
            state.life.remove(owner);
            state.opaque_types.remove(owner);
        }
        state.heap.retain(|cell, _| !value.refs.contains(&cell.owner));
        state.opaque_calls.remove(&site);
    }

    pub(super) fn grow(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        at: Ref,
        name: &str,
        args: &[Ref],
        inputs: &[Value],
        spread: bool,
    ) {
        let Some((arg, pointer)) = args.first().zip(inputs.first()) else {
            return;
        };
        let typ = self.typ(*arg, frame);
        let Type::Pointer(array) = typ.storage_shape() else {
            self.gap(at, "growth needs a tracked dynamic-array header pointer");
            return;
        };
        let Type::Dynamic(elem) = array.storage_shape() else {
            self.gap(at, "growth contract supports ordinary dynamic arrays only");
            return;
        };
        // Odin's ordinary dynamic-array growth operations explicitly accept a
        // nil header pointer. Its nil branch has no storage effects.
        frame.pointer_conditions.extend(
            pointer
                .refs
                .iter()
                .filter(|o| matches!(o, Origin::Input(..)))
                .cloned(),
        );
        if pointer.pointer == NIL {
            return;
        }
        let nil_state = (pointer.pointer & NIL != 0).then(|| state.clone());
        let mut checked_pointer = pointer.clone();
        checked_pointer.pointer = NON_NIL;
        checked_pointer.pointer_guarded = true;
        self.pointer_access(state, &checked_pointer, at, frame);
        let locations = self.locations(pointer);
        if locations.len() != 1 || locations.iter().any(|l| l.path.iter().any(|p| p == "[]")) {
            self.gap(at, "growth needs one stable header location");
            return;
        }
        let old = self.load_memory(state, &locations, array, at);
        self.valid_head(state, &old, at, frame);
        if spread && !(args.len() == 2 && matches!(self.typ(args[1], frame).storage_shape(),
            Type::Slice(source) if source.storage_shape() == elem.storage_shape())
            && !self.reference_type(elem, 0) && !self.contains_callback(elem, 0)) {
            self.gap(at, "spread append needs a bounded element-copy contract");
            return;
        }
        if name == "append" && !self.reference_type(elem, 0) && !self.contains_callback(elem, 0) {
            let location = locations.first().unwrap();
            if let Origin::Stack(local) = location.owner {
                if location.path == ["^"] && self.exclusive_append_local(local, frame.procedure) {
                    for item in &inputs[1..] { self.valid(state, item, at, frame); }
                    let owner = Origin::Owned(local, 0);
                    state.life.insert(owner.clone(), LIVE);
                    let header = Value { refs:BTreeSet::from([owner]), ..Value::default() };
                    self.bind_owners(state, frame, local, &header);
                    self.store_memory(state, frame, &locations, &header, at, true);
                    return;
                }
            }
        }
        let length = old.length.or_else(|| old.refs.is_empty().then_some(0));
        let capacity = old.capacity.or_else(|| old.refs.is_empty().then_some(0));
        let byte_strings = name == "append"
            && matches!(elem.storage_shape(),Type::Scalar{name,..} if matches!(name.as_str(),"u8"|"byte"))
            && args.get(1).is_some_and(|arg| self.typ(*arg,frame).storage_shape().is_string());
        let amount = if name == "append" {
            if spread {
                inputs[1].length
            } else if byte_strings {
                args[1..].iter().try_fold(0usize,|total,arg| {
                    let Constant::Text(text) = self.r.constant_value(*arg,&frame.bindings,None)? else {return None};
                    total.checked_add(text.len())
                })
            } else {
                Some(inputs.len().saturating_sub(1))
            }
        } else {
            args.get(1).and_then(|arg| {
                let arg = self.argument_value(*arg);
                match self.r.constant_value(arg, &frame.bindings, None) {
                    Some(Constant::Integer(n)) => usize::try_from(n.max(0)).ok(),
                    _ => None,
                }
            })
        };
        let required = if name == "append" {
            length.zip(amount).and_then(|(a, b)| a.checked_add(b))
        } else {
            amount
        };
        // Branches can disagree on the next write index but still agree
        // that the append fits. Keep the write weak in that case.
        let spare = old.guaranteed_spare();
        let fits_join = name == "append" && length.is_none()
            && amount.is_some_and(|n| n > 0 && n <= spare);
        let stable = fits_join || required.zip(capacity).is_some_and(|(n, cap)| n <= cap);
        let contents = self.snapshot(state, &old, at, &mut BTreeSet::new(), 0);
        let mut new = if stable {
            old.clone()
        } else {
            // The resize may move even when the allocator often grows in
            // place. Keep stale headers/views invalid on the relocation path.
            for owner in &old.refs {
                state.set_released(owner, DEAD | LIVE);
            }
            let mut new = self.fresh(state, at, 0);
            if nil_state.is_some() && pointer.refs.len() == 1 && pointer.conditional.is_empty() {
                if let Some((child, parent)) = new.refs.first().zip(pointer.refs.first()) {
                    state.allocation_parents.insert(child.clone(), parent.clone());
                }
            }
            self.initialize_heap(state, &mut new, array, Some(contents));
            new.capacity = required;
            new
        };
        if name == "append" {
            for (i, item) in inputs.iter().skip(1).enumerate() {
                self.valid(state, item, at, frame);
                // Spread and byte-string overloads copy plain elements. The
                // source backing must remain live after any relocation.
                if byte_strings || spread {continue;}
                let key = length
                    .and_then(|len| len.checked_add(i))
                    .map(|n| format!("[{n}]"))
                    .unwrap_or("[]".into());
                let cells = self.indexed(self.locations(&new), &key);
                let item = if matches!(elem.storage_shape(), Type::BigInteger | Type::BigRational) {
                    self.fresh(state, at, i + 1)
                } else {
                    item.clone()
                };
                self.store_memory(state, frame, &cells, &item, at, key != "[]");
            }
            new.length = required;
            new.spare = if fits_join { spare - amount.unwrap() } else { 0 };
        } else if name == "resize" {
            // Newly exposed cells are zeroed even after a shrink/regrowth.
            // An unknown boundary weakly joins zero with previous elements.
            let zero = self.zero(elem, 0);
            if let (Some(old_len), Some(new_len)) = (length, required) {
                if new_len > old_len && new_len - old_len <= MAX_FACTS {
                    for i in old_len..new_len {
                        let cells = self.indexed(self.locations(&new), &format!("[{i}]"));
                        self.store_memory(state, frame, &cells, &zero, at, true);
                    }
                } else if new_len > old_len {
                    self.gap(at, "resize initialization exceeds the element budget");
                }
            } else {
                let cells = self.indexed(self.locations(&new), "[]");
                self.store_memory(state, frame, &cells, &zero, at, false);
            }
            new.length = required;
            new.spare = 0;
        } else if name == "reserve" {
            // A reserve changes capacity, never the length.
            new.length = length;
        }
        if !stable {
            new.capacity = required;
            if matches!(locations.first().unwrap().owner, Origin::Input(..)) {
                if let Some((before, after)) = old.exact_backing().zip(new.exact_backing()) {
                    state.record_growth(before, after);
                }
            }
        }
        if !stable {
            // A successful growth replaces the backing of the same named
            // header. Its old aliases can be stale, but only the new backing
            // still requires cleanup.
            let mut binding = None;
            for owner in old.refs.difference(&old.conditional) {
                binding = binding.or(state.named_owners.remove(owner));
            }
            if let Some(name) = binding.or_else(|| match &locations.first()?.owner {
                Origin::Stack(local) => Some(*local),
                _ => {
                    let arg = self.argument_value(*arg);
                    Some(self.role(arg, "expr").filter(|_| self.kind(arg) == "Unary").unwrap_or(arg))
                }
            }) {
                self.bind_owners(state, frame, name, &new);
            }
        }
        self.store_memory(state, frame, &locations, &new, at, true);
        if let Some(nil_state) = nil_state {
            state.join(&nil_state);
        }
        // Stack-backed headers also have an environment copy; reads prefer
        // their cell, so no caller or alias is silently retargeted.
    }

    pub(super) fn entry_flags(&self, index: usize, path: &[String]) -> Option<(u8, u8)> {
        self.entries
            .last()?
            .get(&Origin::Input(index, entry_path(path)))
            .copied()
    }

    pub(super) fn entry_facts(&mut self, state: &State, inputs: &[Value], at: Ref) -> EntryFacts {
        fn visit(
            state: &State,
            value: &Value,
            index: usize,
            path: Vec<String>,
            facts: &mut EntryFacts,
            seen: &mut BTreeSet<Location>,
            budget: &mut usize,
        ) {
            if *budget == 0 || path.len() > 24 {
                *budget = 0;
                return;
            }
            *budget -= 1;
            if value.callable != 0 || value.pointer != 0 {
                let flags = facts
                    .entry(Origin::Input(index, entry_path(&path)))
                    .or_default();
                flags.0 |= value.callable;
                flags.1 |= value.pointer;
            }
            for (name, field) in &value.fields {
                let mut path = path.clone();
                path.push(name.clone());
                visit(state, field, index, path, facts, seen, budget);
            }
            for location in &value.locations {
                if !seen.insert(location.clone()) {
                    *budget = 0;
                    continue;
                }
                for (cell, item) in &state.heap {
                    if cell.owner != location.owner || !cell.path.starts_with(&location.path) {
                        continue;
                    }
                    let mut next = path.clone();
                    if location.path.last().is_some_and(|p| p == "^") {
                        next.push("^".into());
                    }
                    next.extend_from_slice(&cell.path[location.path.len()..]);
                    visit(state, item, index, next, facts, seen, budget);
                }
                seen.remove(location);
            }
        }
        let mut facts = EntryFacts::new();
        let mut budget = MAX_FACTS;
        for (i, input) in inputs.iter().enumerate() {
            visit(
                state,
                input,
                i,
                vec![],
                &mut facts,
                &mut BTreeSet::new(),
                &mut budget,
            );
        }
        if budget == 0 {
            self.gap(
                at,
                "nullable entry graph requires a deeper or cyclic nullability summary",
            );
        }
        // Only departures from the valid, non-null formal entry need another
        // cache key. Exact element paths share a conservative wildcard entry.
        facts.retain(|_, (c, p)| *c & NIL != 0 || *p & NIL != 0);
        facts
    }

    pub(super) fn owned_shape(
        &mut self,
        state: &mut State,
        typ: &Type,
        at: Ref,
        slot: usize,
        path: Vec<String>,
        depth: usize,
    ) -> Value {
        if depth > 24 || state.life.len() + state.heap.len() + state.opaque_types.len() > MAX_FACTS
        {
            self.gap(
                at,
                "opaque result ownership shape exceeds the bounded type/fact budget",
            );
            return Value {
                unknown: true,
                ..Value::default()
            };
        }
        match typ.storage_shape() {
            Type::Function(..) => Value {
                callable: NIL | NON_NIL,
                opaque_callable: true,
                ..Value::default()
            },
            Type::Array { elem, length } if self.reference_type(elem, 0) => {
                // Even an element the source never indexes can carry an owner.
                let mut value = Value::default();
                let remaining = MAX_FACTS.saturating_sub(state.life.len() + state.opaque_types.len());
                let count = length.and_then(|n| usize::try_from(n).ok());
                if let Some(count) = count.filter(|n| *n <= remaining) {
                    for i in 0..count {
                        let key = format!("[{i}]");
                        let mut child = path.clone();
                        child.push(key.clone());
                        let item = self.owned_shape(state, elem, at, slot, child, depth + 1);
                        value.fields.insert(key, item);
                        if i + 1 < count && state.life.len() + state.opaque_types.len() > MAX_FACTS {
                            self.gap(at, "nested owned array exceeds the bounded element budget");
                            value.unknown = true;
                            break;
                        }
                    }
                } else {
                    // Keep the untouched portion as one obligation. Exact
                    // elements acquire their own identities when projected.
                    let root = Origin::Opaque(at, slot, path.clone());
                    state.life.entry(root.clone()).or_insert(LIVE);
                    state.opaque_types.insert(root, typ.clone());
                    value.opaque = Some((at, slot, path));
                }
                value
            }
            Type::Array { .. } | Type::Fixed { .. } | Type::Vector { .. } => {
                state
                    .opaque_types
                    .insert(Origin::Opaque(at, slot, path.clone()), typ.clone());
                Value {
                    opaque: Some((at, slot, path)),
                    ..Value::default()
                }
            }
            Type::Struct(_) | Type::Record(..) | Type::Anonymous(_) => {
                let mut value = Value::default();
                for (name, typ) in self.r.record_fields(typ) {
                    if name == "_" {
                        continue;
                    }
                    let mut path = path.clone();
                    path.push(name.clone());
                    value.fields.insert(
                        name,
                        self.owned_shape(state, &typ, at, slot, path, depth + 1),
                    );
                }
                value
            }
            Type::Union(..) => {
                let mut value = self.zero(typ, 0);
                for typ in self.r.union_variants(typ) {
                    let name = variant_key(&typ);
                    let mut path = path.clone();
                    path.push(name.clone());
                    value.fields.insert(
                        name,
                        self.owned_shape(state, &typ, at, slot, path, depth + 1),
                    );
                }
                value
            }
            Type::Soa(elem) if !self.reference_type(elem, 0) && !self.contains_callback(elem, 0) => {
                // All columns share one allocation. Plain row fields carry no
                // individual owners that would need mapping between columns.
                let owner = Origin::Opaque(at, slot, path);
                state.life.entry(owner.clone()).or_insert(LIVE);
                state.opaque_types.insert(owner.clone(), typ.clone());
                Value { refs: BTreeSet::from([owner]), ..Value::default() }
            }
            Type::Slice(_)
            | Type::Dynamic(_)
            | Type::String { .. }
            | Type::BigInteger
            | Type::BigRational => {
                let origin = Origin::Opaque(at, slot, path);
                state.opaque_types.insert(origin.clone(), typ.clone());
                state.life.entry(origin.clone()).or_insert(LIVE);
                Value {
                    refs: BTreeSet::from([origin.clone()]),
                    locations: BTreeSet::from([Location {
                        owner: origin,
                        path: vec![],
                    }]),
                    ..Value::default()
                }
            }
            _ if self.reference_type(typ, 0) => {
                self.gap(
                    at,
                    "opaque result has no supported public fn ownership shape",
                );
                Value {
                    unknown: true,
                    ..Value::default()
                }
            }
            _ => Value::default(),
        }
    }
}
