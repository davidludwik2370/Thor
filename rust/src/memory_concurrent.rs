//! A job is a linear obligation. One pending exclusive job excludes *all*
//! accesses through its origin. Shared jobs exclude writes and retirement.
//! There is no interleaving search. Only a completed join restores access.
use super::*;
#[path = "memory_payload.rs"]
mod payload;
use crate::ast::Source;
#[path = "memory_worker_rules.rs"]
mod worker_rules;
use crate::diagnostic::{Error, Result};
use interfaces::Ticket;

pub(super) fn imports(s: &Source) -> bool {
    s.thor
        && !s.excluded
        && s.raw.contains("thor:worker")
        && s.nodes.iter().any(|n| {
            n.kind == "Import"
                && matches!(n.op.trim_matches('"'), "thor:workers" | "thor:worker_copy")
        })
}

pub(super) fn member(r: &Resolver<'_>, at: Ref) -> Option<String> {
    let s = &r.sources[at.file];
    if s.node(at.node).kind != "Selector" {
        return None;
    }
    let base = s.role(at.node, "expr")?;
    if s.node(base).kind != "Ident" {
        return None;
    }
    let imports = r.namespace_imports(at.file, s.text(base));
    let path = imports
        .iter()
        .find(|p| *p == "thor:workers" || *p == "thor:worker_copy")?;
    crate::evaluation::library_member(r, at, path)
}

// No indirect API aliases or taking the address of an operation. Local
// aliases of a job are fine and share the same tracked ticket.
pub(super) fn callers(
    r: &Resolver<'_>,
    plan: Option<&crate::evaluation::Plan>,
) -> Result<Vec<(Ref, Ref)>> {
    let mut out = Vec::new();
    for (file, s) in r.sources.iter().enumerate().filter(|(_, s)| imports(s)) {
        for selection in &s.selections {
            if matches!(
                selection.path.trim_matches('"'),
                "thor:workers" | "thor:worker_copy"
            ) {
                return Err(Error::at(
                    s,
                    s.node(NodeId(0)).span,
                    "contract: Import each worker package as a namespace and qualify worker operations.",
                ));
            }
        }
        for (i, n) in s.nodes.iter().enumerate() {
            if n.kind != "Selector" || plan.is_some_and(|p| !p.emits(s, NodeId(i))) {
                continue;
            }
            let at = Ref {
                file,
                node: NodeId(i),
            };
            let Some(name) = member(r, at) else { continue };
            if matches!(name.as_str(), "Cell" | "Counter")
                && n.parent.is_some_and(|f| {
                    s.node(f).kind == "Field" && s.role(f, "type") == Some(at.node)
                })
            {
                continue;
            }
            if matches!(name.as_str(), "Shared" | "Read_Guard" | "Write_Guard")
                && n.parent.is_some_and(|c| {
                    s.role(c, "callee") == Some(at.node)
                        && s.node(c).parent.is_some_and(|f| {
                            s.node(f).kind == "Field" && s.role(f, "type") == Some(c)
                        })
                })
            {
                continue;
            }
            if !r.active_definition(at) {
                continue;
            }
            let owner = s
                .ancestors(at.node)
                .find(|&p| s.node(p).kind == "Procedure");
            let call = n
                .parent
                .filter(|&id| s.node(id).kind == "Call" && s.role(id, "callee") == Some(at.node));
            if let (Some(p), Some(c)) = (owner, call) {
                if let (Some(decl), Some(body)) = (s.node(p).parent, s.role(p, "body")) {
                    if s.node(body).span.contains(s.node(c).span) {
                        out.push((Ref { file, node: decl }, at));
                        continue;
                    }
                }
            }
            return Err(Error::at(s,n.span,"contract: Call a worker operation directly inside a checked procedure. Do not store it or use it in a default argument."));
        }
    }
    Ok(out)
}

#[derive(Clone, Copy)]
pub(super) struct Borrow {
    ticket: usize,
    root: usize,
    writing: bool,
    span: Option<(i128, i128)>,
}
impl Borrow {
    pub(super) fn outlives_array(&self, st: &State, first: usize) -> bool {
        self.root >= first
            && st.objects[self.root].local_array
            && !st.objects[self.ticket].effect.consume
    }
}
impl State {
    pub(super) fn permits_worker_access(&self, v: View, writing: bool) -> bool {
        self.permits_worker_span(v, writing, None)
    }
    pub(super) fn permits_worker_span(
        &self,
        v: View,
        writing: bool,
        span: Option<(i128, i128)>,
    ) -> bool {
        self.jobs.iter().all(|j| {
            if let (Some((lo, hi)), Some((a, b))) = (span, j.span) {
                if worker_rules::apart(lo == hi, a == b, hi <= a, b <= lo) {
                    return true;
                }
            }
            worker_rules::permitted(
                self.objects[j.ticket].effect.consume,
                self.roots(&v).contains(&j.root),
                j.writing,
                writing,
            )
        })
    }
}

pub(super) fn handle_type(r: &Resolver<'_>, t: Ref) -> Option<Ticket> {
    let s = &r.sources[t.file];
    if let Some(callee) = s.role(t.node, "callee") {
        return match member(r, Ref { node: callee, ..t })?.as_str() {
            "Shared" => Some(Ticket::Cell),
            "Read_Guard" => Some(Ticket::Reader),
            "Write_Guard" => Some(Ticket::Writer),
            _ => None,
        };
    }
    match member(r, t)?.as_str() {
        "Cell" => Some(Ticket::Cell),
        "Counter" => Some(Ticket::Counter),
        _ => None,
    }
}

pub(super) fn closes(kind: Ticket, name: &str) -> bool {
    use Ticket::*;
    matches!(
        (kind, name),
        (ScopedJob, "wait") | (Cell | WeakCell | Counter, "release") | (Reader | Writer, "unlock")
    )
}

impl Proof<'_, '_, '_> {
    // Do not reuse an ordinary summary in a worker. E.g. even a local
    // shared.create(0) mutates a process-wide, single-threaded pool.
    fn worker_body(&mut self, at: Ref, d: usize) -> Option<Rc<Summary>> {
        let Some(&p) = self
            .shapes
            .procedure(at, d)
            .and_then(|p| self.procedures.get(&p))
        else {
            self.gap = Some((
                at,
                "Use a known worker procedure so its effects can be checked.",
            ));
            return None;
        };
        let mut worker = Proof {
            checked_fns: None,
            r: self.r,
            procedures: self.procedures,
            shapes: self.shapes,
            summaries: HashMap::new(),
            induction: HashMap::new(),
            coverage: self.coverage,
            conflicts: HashMap::new(),
            gap: None,
            cause: None,
            mode: ContractMode::Worker,
            transfers: true,
            site: None,
        };
        let result = worker.summary(p, d + 1);
        if result.is_none() {
            self.cause = worker.cause;
            self.gap=worker.gap.or(Some((worker.site.unwrap_or(at),"Cannot prove this worker's effects. Use a direct target with no global access, escaping references or thread-local handles.")));
        }
        result
    }

    fn job(&mut self, x: Ref, kind: Ticket, st: &mut State) -> Value {
        let ticket = st.new_object(None);
        st.objects[ticket.id].obligation = Some(x);
        self.cover_allocation(x);
        Value::Ticket(ticket, kind)
    }
    fn receive_payload(
        &mut self,
        x: Ref,
        ticket: usize,
        st: &mut State,
        d: usize,
    ) -> Option<Value> {
        let layout = st.objects[ticket].payload?;
        self.recover_payload(x, st.packs[layout].items.first()?.1, st, d + 1)
    }
    pub(super) fn worker_call(
        &mut self,
        x: Ref,
        name: &str,
        st: &mut State,
        d: usize,
    ) -> Option<Value> {
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        let args = s.group(x.node, "args");
        if args.iter().any(|&id| s.node(id).kind == "FieldValue") {
            return None;
        }
        match (name, args) {
            ("spawn" | "read" | "write", [data, func]) | ("split_write", [data, _, func])
                if self.transfer_context(x) =>
            {
                let value = self.expr(at(*data), st, d + 1)?;
                if name == "split_write" {
                    self.plain(at(args[1]), st, d + 1)?;
                }
                let shared = name == "read";
                self.check_action(at(*func), shared, value, st, d + 1)?;
                if name == "spawn" {
                    self.take_payload(at(*data), value, st, d + 1)?;
                    let result = self.job(x, Ticket::MovedJob, st);
                    self.save_layout(result, value, st)?;
                    return Some(result);
                }
                let result = self.job(x, Ticket::ScopedJob, st);
                let Value::Ticket(t, _) = result else {
                    return None;
                };
                self.lend_payload(at(*data), value, st, t.id, !shared, d + 1)?;
                Some(result)
            }
            ("partition", [data, count, func]) if self.standalone(x) => {
                let v = self.view(at(*data), st, d + 1)?;
                self.plain(at(*count), st, d + 1)?;
                self.check_action(at(*func), false, Value::Buffer(v), st, d + 1)?;
                if st.roots(&v).iter().any(|&id| {
                    let o = &st.objects[id];
                    o.dynamic || o.rows.is_some() || o.place.is_some()
                }) {
                    return None;
                }
                st.touch(
                    v,
                    Effect {
                        read: true,
                        write: true,
                        exclusive: true,
                        ..Effect::default()
                    },
                )?;
                Some(Value::Unit)
            }
            ("write_range", [data, lo, hi, func]) if self.transfer_context(x) => {
                // A binding lookup only. Reading through the ordinary expression
                // path would treat this submission as a read of the entire slice.
                let Value::Buffer(v) = self.binding(at(*data), st)? else {
                    return None;
                };
                let o = &st.objects[v.id];
                if !v.whole
                    || v.loan.is_some()
                    || o.rows.is_some()
                    || o.dynamic
                    || o.place.is_some()
                {
                    self.gap = Some((
                        at(*data),
                        "Specify disjoint ranges relative to the same whole slice, not a subview.",
                    ));
                    return None;
                }
                let bounds = self
                    .shapes
                    .untyped_integer(at(*lo), d + 1)
                    .zip(self.shapes.untyped_integer(at(*hi), d + 1));
                let Some((lo, hi)) = bounds.filter(|&(lo, hi)| 0 <= lo && lo <= hi) else {
                    self.gap=Some((x,"Use ordered constant bounds for write_range, or partition for a runtime split."));
                    return None;
                };
                self.check_action(at(*func), false, Value::Buffer(v), st, d + 1)?;
                if st.access_span(v, true, false, Some((lo, hi))).is_none() {
                    self.gap=Some((x,"This range may overlap live work. Use disjoint intervals or wait for the earlier worker."));
                    return None;
                }
                let effect = &mut st.objects[v.id].effect;
                effect.exclusive = true;
                effect.read = true;
                effect.write = true;
                let job = self.job(x, Ticket::ScopedJob, st);
                let Value::Ticket(t, _) = job else {
                    return None;
                };
                st.jobs.push(Borrow {
                    ticket: t.id,
                    writing: true,
                    root: v.id,
                    span: Some((lo, hi)),
                });
                Some(job)
            }
            ("join" | "wait", [task]) => {
                let Value::Ticket(v, k) = self.expr(at(*task), st, d + 1)? else {
                    return None;
                };
                let returns = match k {
                    Ticket::MovedJob => true,
                    Ticket::Listening(sender) => {
                        let sent = &st.objects[sender];
                        if !worker_rules::delivered(
                            sent.listening,
                            sent.effect.consume,
                            sent.released_when.is_some(),
                            st.objects[v.id].effect.consume,
                        ) {
                            self.gap = Some((
                                x,
                                "Send a whole owner on every path before joining this receiver.",
                            ));
                            return None;
                        }
                        true
                    }
                    _ => false,
                };
                let moved = returns && name == "join" && self.transfer_context(x);
                if !(moved || closes(k, name) && self.standalone(x)) || st.release(v).is_none() {
                    self.gap=Some((x,"Complete a job once. Use wait for a borrow or bind the owner returned by join."));
                    return None;
                }
                if !moved {
                    return Some(Value::Unit);
                }
                let owner = if let Ticket::Listening(sender) = k {
                    sender
                } else {
                    v.id
                };
                self.receive_payload(x, owner, st, d + 1)
            }
            ("channel", []) | ("channel", [_]) if self.transfer_context(x) => {
                if !args.is_empty() && !values::number(self.r, at(args[0])) {
                    return None;
                }
                let job = self.job(x, Ticket::Channel, st);
                let Value::Ticket(v, _) = job else {
                    return None;
                };
                self.save_layout(job, Value::Buffer(v), st)?;
                Some(job)
            }
            ("message", [ty]) | ("queue", [ty, _]) if self.transfer_context(x) => {
                let kind = if name == "queue" {
                    let Some(cap) = self
                        .shapes
                        .untyped_integer(at(args[1]), d + 1)
                        .and_then(|n| usize::try_from(n).ok())
                        .filter(|&n| n > 0)
                    else {
                        self.gap = Some((
                            at(args[1]),
                            "Use a positive constant capacity for a checked worker queue.",
                        ));
                        return None;
                    };
                    Ticket::Queue(cap)
                } else {
                    Ticket::Channel
                };
                let job = self.job(x, kind, st);
                let Value::Ticket(v, _) = job else {
                    return None;
                };
                let layout = match self.kind(at(*ty))? {
                    Kind::Plain => Value::Plain,
                    Kind::Buffer => Value::Buffer(v),
                    Kind::Record(record) => {
                        Value::Pack(self.handle_record(record, true, v, st, d + 1)?)
                    }
                    _ => return None,
                };
                self.save_layout(job, layout, st)?;
                Some(job)
            }
            ("counter", [val]) => {
                self.plain(at(*val), st, d + 1)?;
                Some(self.job(x, Ticket::Counter, st))
            }
            ("cell" | "cell_copy", [val]) => {
                let deep = name == "cell_copy";
                let payload = if deep {
                    Some(self.copy_source(at(*val), st, d + 1)??)
                } else {
                    let input = self.expr(at(*val), st, d + 1)?;
                    self.inline_value(x, input, st, d + 1)?
                };
                let result = self.job(x, Ticket::Cell, st);
                let Value::Ticket(v, _) = result else {
                    return None;
                };
                st.objects[v.id].payload = payload;
                st.objects[v.id].graph_cell = deep;
                Some(result)
            }
            ("free_snapshot", [snap]) if self.standalone(x) => {
                let Value::Snapshot(v, _) = self.expr(at(*snap), st, d + 1)? else {
                    return None;
                };
                st.release(v)?;
                Some(Value::Unit)
            }
            (_, [handle, ..]) => {
                use Ticket::*;
                let Value::Ticket(v, k) = self.expr(at(*handle), st, d + 1)? else {
                    return None;
                };
                if st.read(v).is_none() {
                    self.gap=Some((at(*handle),"This worker handle has been closed. Copies share one obligation. Retain a separate reference for independent use."));
                    return None;
                }
                match (name, k, &args[1..]) {
                    ("listen", Channel, [func]) if self.transfer_context(x) => {
                        let input = st.packs[st.objects[v.id].payload?].items.first()?.1;
                        self.check_action(at(*func), false, input, st, d + 1)?;
                        if st.objects[v.id].listening {
                            self.gap = Some((x, "A channel accepts only one listener."));
                            return None;
                        }
                        st.objects[v.id].listening = true;
                        Some(self.job(x, Listening(v.id), st))
                    }
                    ("cancel", Channel, [listener]) if self.standalone(x) => {
                        let Value::Ticket(r, Listening(sender)) =
                            self.expr(at(*listener), st, d + 1)?
                        else {
                            return None;
                        };
                        if !worker_rules::cancel_ok(
                            sender == v.id,
                            st.objects[v.id].listening,
                            st.objects[v.id].effect.consume,
                            st.objects[r.id].effect.consume,
                        ) {
                            self.gap =
                                Some((x, "Cancel only the matching listener before sending."));
                            return None;
                        }
                        st.release(r)?;
                        st.release(v)?;
                        Some(Value::Unit)
                    }
                    ("send", Channel, [data]) if self.standalone(x) => {
                        if !st.objects[v.id].listening {
                            self.gap = Some((x, "Start a listener before sending."));
                            return None;
                        }
                        let value = self.expr(at(*data), st, d + 1)?;
                        self.take_payload(at(*data), value, st, d + 1)?;
                        st.release(v)?;
                        Some(Value::Unit)
                    }
                    ("submit", Queue(cap), [data, func]) if self.standalone(x) => {
                        let pending = st.objects[v.id].pending_results;
                        if !worker_rules::queue_ok(true, false, pending >= cap, pending == 0) {
                            self.gap=Some((x,"The worker queue is full. Receive a result before submitting again."));
                            return None;
                        }
                        let input = st.packs[st.objects[v.id].payload?].items.first()?.1;
                        self.check_action(at(*func), false, input, st, d + 1)?;
                        let value = self.expr(at(*data), st, d + 1)?;
                        self.take_payload(at(*data), value, st, d + 1)?;
                        st.read(v)?;
                        st.objects[v.id].pending_results += 1;
                        Some(Value::Unit)
                    }
                    ("receive", Queue(cap), []) if self.transfer_context(x) => {
                        let pending = st.objects[v.id].pending_results;
                        if !worker_rules::queue_ok(false, true, pending >= cap, pending == 0) {
                            self.gap = Some((
                                x,
                                "There is no pending job on this queue. Submit before receiving.",
                            ));
                            return None;
                        }
                        st.objects[v.id].pending_results -= 1;
                        self.receive_payload(x, v.id, st, d + 1)
                    }
                    ("close", Queue(cap), []) if self.standalone(x) => {
                        let pending = st.objects[v.id].pending_results;
                        if !worker_rules::queue_ok(false, false, pending >= cap, pending == 0) {
                            self.gap =
                                Some((x, "Receive all pending owners before closing the queue."));
                            return None;
                        }
                        st.release(v)?;
                        Some(Value::Unit)
                    }
                    ("compare_exchange", Counter, [expected, desired]) => {
                        self.plain(at(*expected), st, d + 1)?;
                        self.plain(at(*desired), st, d + 1)?;
                        st.read(v)?;
                        Some(Value::Plain)
                    }
                    (
                        "exchange" | "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_or"
                        | "fetch_xor",
                        Counter,
                        [value],
                    ) => {
                        self.plain(at(*value), st, d + 1)?;
                        st.read(v)?;
                        Some(Value::Plain)
                    }
                    ("load", Counter, []) => Some(Value::Plain),
                    ("add" | "store", Counter, [val]) if self.standalone(x) => {
                        self.plain(at(*val), st, d + 1)?;
                        st.read(v)?;
                        Some(Value::Unit)
                    }
                    ("valid", Cell, []) => Some(Value::Plain),
                    ("get", Reader | Writer, []) if !st.objects[v.id].graph_cell => {
                        Some(st.objects[v.id].payload.map_or(Value::Plain, Value::Pack))
                    }
                    ("set", Writer, [val])
                        if self.standalone(x) && !st.objects[v.id].graph_cell =>
                    {
                        let value = self.expr(at(*val), st, d + 1)?;
                        self.inline_value(x, value, st, d + 1)?;
                        st.read(v)?;
                        Some(Value::Unit)
                    }
                    ("snapshot", Reader | Writer, []) if st.objects[v.id].graph_cell => {
                        let fresh = st.new_object(None);
                        st.objects[fresh.id].obligation = Some(x);
                        self.cover_allocation(x);
                        let i = self.payload_fields(
                            x,
                            st.objects[v.id].payload?,
                            Some(fresh),
                            st,
                            d + 1,
                        )?;
                        Some(Value::Snapshot(fresh, i))
                    }
                    ("replace_copy", Writer, [val])
                        if self.standalone(x) && st.objects[v.id].graph_cell =>
                    {
                        let src = at(*val);
                        if s.node(*val).kind == "Unary" {
                            self.copy_source(src, st, d + 1)??;
                        } else {
                            let Value::Snapshot(root, _) = self.expr(src, st, d + 1)? else {
                                return None;
                            };
                            st.read(root)?;
                        }
                        st.read(v)?;
                        Some(Value::Unit)
                    }
                    ("retain" | "lock" | "read_lock" | "downgrade", Cell, [])
                    | ("upgrade", WeakCell, []) => {
                        let next = match name {
                            "lock" => Writer,
                            "read_lock" => Reader,
                            "downgrade" => WeakCell,
                            _ => Cell,
                        };
                        let result = self.job(x, next, st);
                        let Value::Ticket(id, _) = result else {
                            return None;
                        };
                        st.objects[id.id].payload = st.objects[v.id].payload;
                        st.objects[id.id].graph_cell = st.objects[v.id].graph_cell;
                        Some(result)
                    }
                    ("start_cell", Cell, [func]) | ("start_counter", Counter, [func])
                        if self.transfer_context(x) =>
                    {
                        let summary = self.worker_body(at(*func), d + 1)?;
                        let [(_, Kind::Synchronized(expected), e)] = summary.params.as_slice()
                        else {
                            return None;
                        };
                        if *expected != k || e.consume || summary.output != Output::Unit {
                            return None;
                        }
                        Some(self.job(x, ScopedJob, st))
                    }
                    (_, _, []) if closes(k, name) && self.standalone(x) => {
                        if st.release(v).is_none() {
                            self.gap=Some((x,"This handle is borrowed by the worker. Only release an independently acquired reference."));
                            return None;
                        }
                        Some(Value::Unit)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}
