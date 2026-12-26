// Structured payloads are checked by generation, not by field spelling.
// Odin checks nominal compatibility. The ownership proof additionally visits
// every initialized leaf, including fields a callback never reads.
use super::*;

impl Proof<'_, '_, '_> {
    pub(super) fn check_action(
        &mut self,
        target: Ref,
        shared: bool,
        input: Value,
        st: &State,
        d: usize,
    ) -> Option<()> {
        let summary = self.worker_body(target, d + 1)?;
        if summary.params.len() != 1 + summary.paths.len()
            || summary.output != Output::Unit
            || !summary.params.iter().all(|(_, kind, e)| {
                matches!(
                    kind,
                    Kind::Plain | Kind::Record(_) | Kind::Buffer | Kind::Rows
                ) && worker_rules::callback(
                    e.consume || e.owner.is_some() || e.forwarded,
                    e.drain,
                    e.write || e.exclusive,
                    shared,
                )
            })
        {
            self.gap=Some((target,"A read worker must only read. No worker may release, transfer or return the submitted storage."));
            return None;
        }
        // In particular, []$T checked as a flat buffer must never receive
        // [][]int. A row header copy would duplicate ownership of that row.
        for (i, (_, kind, _)) in summary.params.iter().enumerate() {
            let mut actual = input;
            if i > 0 {
                let (root, path) = summary.paths.get(i - 1)?;
                if *root != 0 {
                    return None;
                }
                for name in path.split('.') {
                    self.step(target, d + 1)?;
                    actual = st.field(actual, name)?;
                }
            }
            match (kind, actual) {
                (Kind::Plain, v) if v.scalar() => (),
                (Kind::Record(_), Value::Pack(_)) => (),
                (Kind::Buffer, Value::Buffer(v)) if st.objects[v.id].rows.is_none() => (),
                (Kind::Rows, Value::Buffer(v)) if st.objects[v.id].rows == Some(Rows::Full) => (),
                _ => {
                    self.gap=Some((target,"The worker must preserve the ownership shape of its input. Use a matching record or slice specialization."));
                    return None;
                }
            }
        }
        Some(())
    }

    pub(super) fn save_layout(&self, job: Value, value: Value, st: &mut State) -> Option<()> {
        let Value::Ticket(v, _) = job else {
            return None;
        };
        let Value::Pack(index) = st.pack(None, vec![(String::new(), value)]) else {
            return None;
        };
        st.objects[v.id].payload = Some(index);
        Some(())
    }

    // Reconstruct fresh authority at join, never forward an old storage id.
    // The old layout is used only to determine which fields need owners.
    pub(super) fn recover_payload(
        &mut self,
        x: Ref,
        value: Value,
        st: &mut State,
        d: usize,
    ) -> Option<Value> {
        self.step(x, d)?;
        match value {
            Value::Pack(i) => {
                let pack = st.packs.get(i)?.clone();
                let mut items = Vec::with_capacity(pack.items.len());
                for (name, child) in &pack.items {
                    items.push((name.clone(), self.recover_payload(x, *child, st, d + 1)?));
                }
                Some(st.pack(pack.ty, items))
            }
            Value::Buffer(v) => {
                let new = st.new_object(None);
                st.objects[new.id].obligation = Some(x);
                st.objects[new.id].rows = st.objects[v.id].rows;
                Some(Value::Buffer(new))
            }
            v if v.scalar() => Some(Value::Plain),
            _ => None,
        }
    }

    pub(super) fn take_payload(
        &mut self,
        x: Ref,
        value: Value,
        st: &mut State,
        d: usize,
    ) -> Option<()> {
        self.payload_access(x, value, st, None, true, d)
    }
    pub(super) fn lend_payload(
        &mut self,
        x: Ref,
        value: Value,
        st: &mut State,
        ticket: usize,
        writing: bool,
        d: usize,
    ) -> Option<()> {
        self.payload_access(x, value, st, Some(ticket), writing, d)
    }

    // A failed access does not imply another worker is running. Diagnose
    // from the same generation that failed, including inside a record.
    fn payload_failure(&mut self, x: Ref, v: View, st: &State, moving: bool) {
        self.cause = st.prior_release(x, v);
        let object = &st.objects[v.id];
        let reason = if object.released_when.is_some() {
            "This worker argument may have been released or moved. Submit it only on the path that retains ownership."
        } else if object.effect.consume {
            if moving {
                "This worker argument contains storage already released or moved. Transfer each live owner only once, even across different fields."
            } else {
                "This worker argument contains storage already released or moved. Keep the owner live until the worker finishes."
            }
        } else if v.loan.is_some_and(|i| st.loans[i].invalid) {
            "This worker argument contains an invalidated view. Borrow again from the live owner after the conflicting access."
        } else if moving && (!v.whole || v.loan.is_some()) {
            "Move a whole owner into the worker. A borrowed view cannot transfer ownership."
        } else {
            "Wait for conflicting workers or give each writable field distinct storage."
        };
        self.gap = Some((x, reason));
    }

    fn payload_access(
        &mut self,
        x: Ref,
        value: Value,
        st: &mut State,
        ticket: Option<usize>,
        writing: bool,
        d: usize,
    ) -> Option<()> {
        self.step(x, d)?;
        match value {
            Value::Pack(i) => {
                let pack = st.packs.get(i)?.clone();
                if pack.ty.is_none() || pack.dynamic {
                    return None;
                }
                for (_, child) in &pack.items {
                    self.payload_access(x, *child, st, ticket, writing, d + 1)?;
                }
                Some(())
            }
            Value::Buffer(v) => {
                let [id] = st.roots(&v) else { return None };
                let root = *id;
                let obj = &st.objects[root];
                let table = obj.rows == Some(Rows::Full);
                if obj.dynamic
                    || obj.place.is_some()
                    || ticket.is_none() && (obj.local_array || obj.param.is_some())
                    || obj.rows.is_some() && !table
                {
                    self.gap=Some((x,"Use stable owned storage for every worker field. Check for aliases, dynamic storage or incomplete rows."));
                    return None;
                }
                if let Some(token) = ticket {
                    if st
                        .touch(
                            v,
                            Effect {
                                read: true,
                                exclusive: writing,
                                write: writing,
                                scoped_read: !writing,
                                ..Effect::default()
                            },
                        )
                        .is_none()
                    {
                        self.payload_failure(x, v, st, false);
                        return None;
                    }
                    st.jobs.push(Borrow {
                        ticket: token,
                        root,
                        writing,
                        span: None,
                    });
                } else {
                    if !v.whole || v.loan.is_some() || st.access(v, true, true).is_none() {
                        self.payload_failure(x, v, st, true);
                        return None;
                    }
                    // Transfer the table as one unit, including its live rows.
                    st.objects[root].effect.consume = true;
                    st.objects[root].release_site = Some(x);
                }
                Some(())
            }
            v if v.scalar() => Some(()),
            _ => {
                self.gap=Some((x,"This payload contains a non-transferable reference. Use owned fields or an explicit synchronized handle."));
                None
            }
        }
    }
}

impl Proof<'_, '_, '_> {
    // Rebuild the formal shape without borrowing the caller's actual values.
    // A snapshot substitutes a fresh owner for every placeholder below.
    pub(crate) fn describe_handle(
        &mut self,
        ty: Ref,
        handle: View,
        st: &mut State,
        d: usize,
    ) -> Option<()> {
        let s = &self.r.sources[ty.file];
        if s.node(ty.node).kind != "Call" {
            return Some(());
        }
        let [arg] = s.group(ty.node, "args") else {
            return None;
        };
        let deep = s.node(*arg).kind == "PointerType" && s.node(*arg).op.is_empty();
        let node = if deep { s.role(*arg, "elem")? } else { *arg };
        match self.kind(Ref { node, ..ty })? {
            Kind::Plain if !deep => Some(()),
            Kind::Record(record) => {
                let layout = self.handle_record(record, deep, handle, st, d + 1)?;
                st.objects[handle.id].graph_cell = deep;
                st.objects[handle.id].payload = Some(layout);
                Some(())
            }
            _ => None,
        }
    }

    pub(super) fn handle_record(
        &mut self,
        ty: Ref,
        deep: bool,
        handle: View,
        st: &mut State,
        d: usize,
    ) -> Option<usize> {
        let mut items = vec![];
        for (name, t, override_kind) in self.field_types(ty, d + 1)? {
            let value = match override_kind.or_else(|| self.kind(t))? {
                Kind::Plain => Value::Plain,
                Kind::Buffer if deep => Value::Buffer(View {
                    whole: false,
                    ..handle
                }),
                Kind::Record(child) => {
                    Value::Pack(self.handle_record(child, deep, handle, st, d + 1)?)
                }
                _ => return None,
            };
            items.push((name, value));
        }
        let Value::Pack(i) = st.pack(Some(ty), items) else {
            return None;
        };
        Some(i)
    }

    // Plain records can leave a guard by value. Strip branch facts too:
    // another writer may have replaced a field before this lock was acquired.
    pub(super) fn inline_value(
        &mut self,
        x: Ref,
        value: Value,
        st: &mut State,
        d: usize,
    ) -> Option<Option<usize>> {
        self.step(x, d)?;
        if value.scalar() {
            return Some(None);
        }
        if let Value::Pack(i) = value {
            let pack = st.packs.get(i)?.clone();
            let ty = pack.ty?;
            let mut items = vec![];
            for (key, child) in &pack.items {
                let clean = self
                    .inline_value(x, *child, st, d + 1)?
                    .map_or(Value::Plain, Value::Pack);
                items.push((key.clone(), clean));
            }
            let Value::Pack(index) = st.pack(Some(ty), items) else {
                return None;
            };
            Some(Some(index))
        } else {
            self.gap=Some((x,"A shared value must contain only inline fields. Use cell_copy(&record) from thor:worker_copy and a snapshot for slice fields."));
            None
        }
    }
}
