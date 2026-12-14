//! Standard operations on scalar slices. Resolve the package and declaration
//! before consulting the table. Vet separately checks the SDK source profile.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Interface {
    Clone,
    Sum,
    Compare,
    Mutate,
    Fill,
}

impl Proof<'_, '_, '_> {
    pub(super) fn interface(&self, callee: Ref) -> Option<Interface> {
        let s = &self.r.sources[callee.file];
        let name = s.text(s.role(callee.node, "field").unwrap_or(callee.node));
        let (package, op) = match name {
            "clone" => ("core:slice", Interface::Clone),
            "equal" => ("core:slice", Interface::Compare),
            "reverse" | "sort" => ("core:slice", Interface::Mutate),
            "fill" => ("core:slice", Interface::Fill),
            "sum" => ("thor:basic", Interface::Sum),
            "sorted" => ("thor:basic", Interface::Clone),
            _ => return None,
        };
        let resolved = if package == "core:slice" {
            self.r.library_member(callee, package)
        } else {
            crate::evaluation::library_member(self.r, callee, package)
        };
        (resolved.as_deref() == Some(name)).then_some(op)
    }

    pub(super) fn apply_interface(
        &mut self,
        x: Ref,
        op: Interface,
        st: &mut State,
        d: usize,
    ) -> Option<Value> {
        let s = &self.r.sources[x.file];
        let args = s.group(x.node, "args");
        let arity = if matches!(op, Interface::Compare | Interface::Fill) {
            2
        } else {
            1
        };
        if args.len() != arity || args.iter().any(|&id| s.node(id).kind == "FieldValue") {
            self.gap=Some((x,"Use the standard scalar slice operation with positional arguments and its default allocator or comparator."));
            return None;
        }
        let arg = |i: usize| Ref { node: args[i], ..x };
        let v = self.view(arg(0), st, d + 1)?;
        if op == Interface::Fill {
            self.plain(arg(1), st, d + 1)?;
        }
        if op == Interface::Compare {
            let other = self.view(arg(1), st, d + 1)?;
            st.read(other)?;
        }
        // Revalidate after all argument effects. A shallow copy of rows
        // would need a different relation and is excluded by view().
        if matches!(op, Interface::Mutate | Interface::Fill) {
            if !self.standalone(x) {
                return None;
            }
            st.touch(
                v,
                Effect {
                    read: true,
                    write: true,
                    ..Effect::default()
                },
            )?;
            return Some(Value::Unit);
        }
        st.read(v)?;
        if op == Interface::Clone {
            let fresh = st.new_object(None);
            st.objects[fresh.id].obligation = Some(x);
            Some(Value::Buffer(fresh))
        } else {
            Some(Value::Plain)
        }
    }
}

// A ticket is an obligation, not a pointer into the pool. A failed
// acquisition yields an inert ticket whose release is also well defined.
// The registered runtime checks generations, kind, and borrow conflicts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Ticket {
    ScopedJob,
    MovedJob,
    Cell,
    WeakCell,
    Reader,
    Writer,
    Counter,
    Channel,
    Listening(usize),
    Queue(usize),
    Strong,
    Weak,
    Read,
    Write,
}

impl Proof<'_, '_, '_> {
    pub(super) fn shared_member(&self, callee: Ref) -> Option<String> {
        let s = &self.r.sources[callee.file];
        let name = s.text(s.role(callee.node, "field").unwrap_or(callee.node));
        if !matches!(
            name,
            "create"
                | "create_copy"
                | "snapshot"
                | "free_snapshot"
                | "replace_copy"
                | "copy_slice"
                | "create_child"
                | "child"
                | "retain"
                | "downgrade"
                | "upgrade"
                | "try_read"
                | "try_write"
                | "valid"
                | "release"
                | "get"
                | "set"
        ) {
            return None;
        }
        crate::evaluation::library_member(self.r, callee, "thor:shared")
            .filter(|resolved| resolved == name)
    }

    pub(super) fn copy_source(
        &mut self,
        x: Ref,
        st: &mut State,
        d: usize,
    ) -> Option<Option<usize>> {
        let s = &self.r.sources[x.file];
        if s.node(x.node).kind != "Unary" || s.node(x.node).op != "&" {
            return None;
        }
        let source = Ref {
            node: s.role(x.node, "expr")?,
            ..x
        };
        let value = self.expr(source, st, d + 1)?;
        match value {
            Value::Pack(i) => {
                self.payload_fields(x, i, None, st, d + 1)?;
                Some(Some(i))
            }
            Value::Buffer(v) if st.objects[v.id].rows.is_none() && !st.objects[v.id].dynamic => {
                st.read(v)?;
                Some(None)
            }
            _ => None,
        }
    }

    // On input check every header, including hidden stale aliases. On output
    // all fields borrow a single fresh graph lifetime. Do not reproduce the
    // source's loans, branch flags or independent cleanup permissions.
    pub(super) fn payload_fields(
        &mut self,
        x: Ref,
        i: usize,
        root: Option<View>,
        st: &mut State,
        d: usize,
    ) -> Option<usize> {
        let pack = st.packs.get(i)?.clone();
        let ty = pack.ty?;
        if pack.dynamic {
            return None;
        }
        let mut items = vec![];
        for (key, val) in &pack.items {
            self.step(x, d)?;
            let field = match *val {
                Value::Pack(j) => Value::Pack(self.payload_fields(x, j, root, st, d + 1)?),
                Value::Buffer(v) => {
                    if let Some(r) = root {
                        Value::Buffer(View { whole: false, ..r })
                    } else {
                        if st.objects[v.id].rows.is_some() || st.read(v).is_none() {
                            self.gap=Some((x,"A shared copy requires live source fields. Check earlier releases and transfers."));
                            return None;
                        }
                        *val
                    }
                }
                v if v.scalar() => Value::Plain,
                _ => return None,
            };
            if root.is_some() {
                items.push((key.clone(), field))
            }
        }
        if root.is_none() {
            return Some(i);
        }
        let Value::Pack(id) = st.pack(Some(ty), items) else {
            return None;
        };
        Some(id)
    }

    pub(super) fn shared_call(
        &mut self,
        x: Ref,
        name: &str,
        st: &mut State,
        d: usize,
    ) -> Option<Value> {
        use Ticket::*;
        let s = &self.r.sources[x.file];
        let args = s.group(x.node, "args");
        if args.len()
            != if matches!(name, "set" | "replace_copy") {
                2
            } else {
                1
            }
        {
            return None;
        }
        let arg = |i: usize| Ref { node: args[i], ..x };
        let payload;
        let kind = if name == "create_copy" {
            payload = self.copy_source(arg(0), st, d + 1)?;
            Strong
        } else if name == "free_snapshot" && self.standalone(x) {
            let Value::Snapshot(v, _) = self.expr(arg(0), st, d + 1)? else {
                return None;
            };
            if st.release(v).is_none() {
                self.gap=Some((x,"This snapshot was already released. All copies share a single cleanup obligation."));
                return None;
            }
            return Some(Value::Unit);
        } else if name == "create" {
            payload = None;
            self.plain(arg(0), st, d + 1)?;
            Strong
        } else {
            let Value::Ticket(v, kind) = self.expr(arg(0), st, d + 1)? else {
                return None;
            };
            if name == "valid" {
                return Some(Value::Plain);
            }
            if st.read(v).is_none() {
                self.gap=Some((x,"A shared ticket was already released. Copies share one ticket. Use retain to obtain an independent reference."));
                return None;
            }
            payload = st.objects[v.id].payload;
            match (name, kind) {
                ("create_child", Strong) | ("child", Read | Write) => Strong,
                ("copy_slice", Read | Write) if payload.is_none() => {
                    let fresh = st.new_object(None);
                    st.objects[fresh.id].obligation = Some(x);
                    self.cover_allocation(x);
                    return Some(Value::Buffer(fresh));
                }
                ("snapshot", Read | Write) => {
                    let fresh = st.new_object(None);
                    st.objects[fresh.id].obligation = Some(x);
                    self.cover_allocation(x);
                    let i = self.payload_fields(x, payload?, Some(fresh), st, d + 1)?;
                    return Some(Value::Snapshot(fresh, i));
                }
                ("replace_copy", Write) if self.standalone(x) => {
                    self.copy_source(arg(1), st, d + 1)?;
                    st.read(v)?;
                    return Some(Value::Unit);
                }
                ("retain", Strong) | ("upgrade", Weak) => Strong,
                ("downgrade", Strong) => Weak,
                ("try_read", Strong) => Read,
                ("try_write", Strong) => Write,
                ("get", Write | Read) => return Some(Value::Plain),
                ("set", Write) if self.standalone(x) => {
                    self.plain(arg(1), st, d + 1)?;
                    st.read(v)?;
                    return Some(Value::Unit);
                }
                ("release", _) if self.standalone(x) => {
                    st.release(v)?;
                    return Some(Value::Unit);
                }
                _ => return None,
            }
        };
        let v = st.new_object(None);
        st.objects[v.id].obligation = Some(x);
        st.objects[v.id].payload = payload;
        self.cover_allocation(x);
        Some(Value::Ticket(v, kind))
    }
}
