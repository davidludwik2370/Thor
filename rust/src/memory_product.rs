//! Named results are ordinary lexical bindings until return. Snapshot every
//! source before publishing a product, then unwind the registered actions.
use super::*;

impl Proof<'_, '_, '_> {
    fn vacant_result(&mut self, st: &mut State, kind: Kind, d: usize) -> Option<Value> {
        match kind {
            Kind::Plain => Some(Value::Plain),
            Kind::Buffer => {
                let slot = st.new_object(None);
                st.objects[slot.id].place = Some(Place::empty(Destination::Slot));
                Some(Value::Buffer(slot))
            }
            Kind::Record(ty) => {
                let mut fields = vec![];
                for (label, t, known) in self.field_types(ty, d + 1)? {
                    self.step(t, d + 1)?;
                    let child = known.or_else(|| self.kind(t))?;
                    let val = self.vacant_result(st, child, d + 1)?;
                    fields.push((label, val));
                }
                Some(st.pack(Some(ty), fields))
            }
            _ => None,
        }
    }

    pub(super) fn result_slots(
        &mut self,
        st: &mut State,
        fields: Ref,
        tuple: bool,
        d: usize,
    ) -> Option<()> {
        let s = &self.r.sources[fields.file];
        let at = |node| Ref { node, ..fields };
        let mut slots = vec![];
        for &field in s.node(fields.node).children.iter() {
            let names = s.group(field, "names");
            // A partly unnamed product can only return explicitly.
            if names.is_empty() || names.iter().any(|&name| s.text(name) == "_") {
                return Some(());
            }
            let kind = self.kind(at(s.role(field, "type")?))?;
            for &n in names {
                self.step(at(n), d + 1)?;
                let key = self.r.symbol(at(n))?;
                slots.push((key, kind));
            }
        }
        for (key, kind) in slots {
            let value = self.vacant_result(st, kind, d + 1)?;
            if st.names.insert(key, value).is_some() {
                return None;
            }
            st.products.push(key);
        }
        st.tuple = tuple;
        Some(())
    }

    pub(super) fn publish_product(&mut self, st: &mut State, value: Value) -> Option<Value> {
        if st.products.is_empty() {
            return Some(value);
        }
        if value == Value::Unit {
            if !st.tuple {
                return st.names.get(st.products.first()?).copied();
            }
            let fields = st
                .products
                .iter()
                .map(|k| Some((String::new(), *st.names.get(k)?)))
                .collect::<Option<Vec<_>>>()?;
            return Some(st.pack(None, fields));
        }
        // An explicit return assigns its values before deferred expressions run.
        if st.tuple {
            let Value::Pack(i) = value else { return None };
            let pack = st.packs.get(i)?;
            if pack.ty.is_some() || pack.items.len() != st.products.len() {
                return None;
            }
            for (&k, (_, v)) in st.products.iter().zip(&pack.items) {
                st.names.insert(k, *v);
            }
        } else {
            st.names.insert(*st.products.first()?, value);
        }
        Some(value)
    }

    pub(super) fn result_root(&self, st: &State, x: Ref) -> bool {
        let s = &self.r.sources[x.file];
        let mut root = x.node;
        while s.node(root).kind == "Selector" {
            let Some(parent) = s.role(root, "expr") else {
                return false;
            };
            root = parent;
        }
        self.r
            .symbol(Ref { node: root, ..x })
            .is_some_and(|id| st.products.contains(&id) || st.named_result == Some(id))
    }

    // Exclude calls with effects in sibling operands and destinations.
    // The ordinary expression checker then validates types and liveness.
    fn snapshot_operand(&mut self, x: Ref, d: usize) -> Option<()> {
        self.step(x, d)?;
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        match s.node(x.node).kind.as_str() {
            "Ident" | "Literal" => Some(()),
            "Selector" | "Paren" => self.snapshot_operand(at(s.role(x.node, "expr")?), d + 1),
            "Slice" | "Index" => {
                for k in ["expr", "low", "high", "index"] {
                    if let Some(i) = s.role(x.node, k) {
                        self.snapshot_operand(at(i), d + 1)?;
                    }
                }
                Some(())
            }
            "Call" if self.r.native_builtin(at(s.role(x.node, "callee")?), "make") => {
                let [_, n] = s.group(x.node, "args") else {
                    return None;
                };
                self.snapshot_operand(at(*n), d + 1)
            }
            _ => None,
        }
    }

    // Evaluate the producer once, before binding any slot. A discarded
    // scalar has no cleanup, but an owned result must have a destination.
    pub(super) fn unpack_call(
        &mut self,
        call: Ref,
        names: &[NodeId],
        st: &mut State,
        d: usize,
    ) -> Option<Vec<Value>> {
        let s = &self.r.sources[call.file];
        let Value::Pack(idx) = self.expr(call, st, d)? else { return None };
        let group = &st.packs[idx];
        if group.ty.is_some() || group.items.len() != names.len() {
            return None;
        }
        let mut items = Vec::with_capacity(names.len());
        for (&node, &(_, value)) in names.iter().zip(&group.items) {
            if s.node(node).kind != "Ident" {
                return None;
            }
            if s.text(node) == "_" && matches!(value, Value::Buffer(v) if v.whole) {
                self.gap = Some((Ref { node, ..call },
                    "An owned result cannot be discarded. Bind and release or transfer it."));
                return None;
            }
            items.push(value);
        }
        Some(items)
    }

    pub(super) fn parallel_write(&mut self, x: Ref, st: &mut State, d: usize) -> Option<()> {
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        let lhs = s.group(x.node, "lhs");
        let rhs = s.group(x.node, "rhs");
        if lhs.len() < 2 || s.node(x.node).op != "=" {
            return None;
        }
        if let [call] = rhs {
            // Limit this form to direct names and flat results. In particular
            // no address computation can depend on an earlier write.
            if s.node(*call).kind != "Call" {
                return None;
            }
            let items = self.unpack_call(at(*call), lhs, st, d + 1)?;
            for (&i, v) in lhs.iter().zip(items) {
                if !v.scalar() && !matches!(v, Value::Buffer(_)) {
                    return None;
                }
                if s.text(i) != "_" {
                    self.rebind(at(i), "=", v, st)?;
                    self.coverage.checked(at(i));
                }
            }
            return Some(());
        }
        if lhs.len() != rhs.len() {
            return None;
        }
        let mut inputs = vec![];
        for &v in rhs {
            self.snapshot_operand(at(v), d + 1)?;
            inputs.push(self.expr(at(v), st, d + 1)?);
        }
        if lhs.iter().all(|&i| s.node(i).kind == "Index") {
            for (&i, v) in lhs.iter().zip(inputs) {
                if !v.scalar() {
                    return None;
                }
                self.snapshot_operand(at(i), d + 1)?;
                let target = self.view(at(s.role(i, "expr")?), st, d + 1)?;
                self.plain(at(s.role(i, "index")?), st, d + 1)?;
                st.touch(
                    target,
                    Effect {
                        write: true,
                        ..Effect::default()
                    },
                )?;
                self.coverage.checked(at(i));
            }
            return Some(());
        }
        // Direct paths only. Selector updates rebuild their record spine.
        // Outstanding owners remain tracked even when no path still names them.
        for (&i, v) in lhs.iter().zip(inputs) {
            match s.node(i).kind.as_str() {
                "Ident" => self.rebind(at(i), "=", v, st)?,
                "Selector" => self.set_field(at(i), st, v, d + 1)?,
                _ => return None,
            }
            self.coverage.checked(at(i));
        }
        Some(())
    }
}
