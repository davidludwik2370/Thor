//! Caller-owned trees from checked fn promotion, #run and thor:pure.
//! Assignment copies headers. Destruction follows the *current* fields and
//! elements, so replacing a child does not release the displaced allocation.
use super::*;

impl Analysis<'_, '_> {
    // Preflight before changing any cells. A view, unresolved choice, opaque
    // write, cycle or weak index cannot prove which allocations are destroyed.
    // Keep the ordinary unknown-call path for those cases.
    fn tree_nodes(
        &mut self,
        state: &State,
        at: Ref,
        ty: &Type,
        value: &Value,
        depth: usize,
        nodes: &mut Vec<Id>,
    ) -> Option<()> {
        if depth > MAX_VALUE_DEPTH || !self.budget(at) {
            return None;
        }
        match base(ty) {
            Type::Struct(def) | Type::Record(def, _)
                if self.r.sources[def.file].node(def.node).op != "raw_union" =>
            {
                if value.unknown || !value.refs.is_empty() {
                    return None;
                }
                let fields = self.r.shared_record_fields(ty);
                if fields.len() > 64 || value.fields.len() > fields.len() {
                    return None;
                }
                for (key, field) in &value.fields {
                    let Key::Field(name) = key else { return None };
                    if name == "_" {
                        return None;
                    }
                    let (_, field_ty) = fields.iter().find(|(n, _)| n == name)?;
                    self.tree_nodes(state, at, field_ty, field, depth + 1, nodes)?;
                }
            }
            Type::Slice(_) | Type::String { .. } => {
                if value.unknown || !value.fields.is_empty() || value.refs.len() > 1 {
                    return None;
                }
                let Some(p) = value.refs.first() else {
                    return Some(());
                };
                if *p != Place::root(p.id) || !self.tree_storage.contains(&p.id) {
                    return None;
                }
                let cell = state.cells.get(&p.id)?;
                if cell.uncertain || cell.value.unknown || !cell.value.refs.is_empty() {
                    return None;
                }
                if let Type::Slice(elem) = base(ty) {
                    if cell.value.has_refs() {
                        for (key, item) in &cell.value.fields {
                            if !matches!(key, Key::Item(Some(_))) {
                                return None;
                            }
                            self.tree_nodes(state, at, elem, item, depth + 1, nodes)?;
                        }
                    }
                } else if cell.value.has_refs() {
                    return None;
                }
                nodes.push(p.id);
            }
            _ if !value.has_refs() && (ty.big_name().is_some() || self.inline_type(ty, 0)) => {}
            _ => return None,
        }
        Some(())
    }

    pub(super) fn clone_tree(
        &mut self,
        state: &mut State,
        f: &Frame,
        at: Ref,
        ty: &Type,
        value: &Value,
    ) -> Option<Value> {
        if matches!(base(ty),Type::String{name,..} if name=="string") {
            self.direct(state, value, at);
            let known = self.group(at, "args").first().and_then(|&arg| {
                let arg = self.role(arg, "value").unwrap_or(arg);
                if self.kind(arg) != "Literal" {
                    return None;
                }
                match self.r.constant_value(arg, &f.bindings, None) {
                    Some(Constant::Text(s)) => Some(!s.is_empty()),
                    _ => None,
                }
            });
            if known == Some(false) {
                return Some(Value::default());
            }
            let mut owned = self.allocate(state, f, at, state.allocator.clone(), Value::default());
            for p in &owned.refs {
                self.tree_storage.insert(p.id);
                if known.is_none() {
                    state.cells.get_mut(&p.id)?.life |= ABSENT;
                    owned.may_nil = true;
                }
            }
            return Some(owned);
        }
        if !matches!(
            base(ty),
            Type::Struct(_) | Type::Record(..) | Type::Slice(_)
        ) || !value.has_refs()
        {
            return None;
        }
        let mut nodes = Vec::new();
        self.tree_nodes(state, at, ty, value, 0, &mut nodes)?;
        if nodes.is_empty() {
            return None;
        }
        let allocator = state.allocator.clone();
        Some(self.promote(state, value, &allocator, at, &mut HashMap::new()))
    }

    pub(super) fn destroy_tree(
        &mut self,
        state: &mut State,
        at: Ref,
        ty: &Type,
        value: &Value,
    ) -> bool {
        if !matches!(
            base(ty),
            Type::Struct(_) | Type::Record(..) | Type::Slice(_) | Type::String { .. }
        ) {
            return false;
        }
        let mut nodes = Vec::new();
        if self
            .tree_nodes(state, at, ty, value, 0, &mut nodes)
            .is_none()
        {
            return false;
        }
        for id in nodes {
            let owner = Value::reference(Place::root(id));
            if self.check_allocator(state, &owner, &state.allocator, at) {
                self.release(state, &owner, at);
            }
        }
        true
    }
}
