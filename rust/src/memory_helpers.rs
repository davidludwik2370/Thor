//! A direct helper can borrow a live local for the duration of a call. Its
//! signature and body must both preserve that contract. Summaries describe
//! valid arguments under the recorded flag and literal-parameter facts.
use super::*;

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct Call {
    target: Ref,
    window: Window,
    literal_inputs: Facts,
    checked_field: Option<(usize, Ref)>,
    // Explicit type arguments belong to this call. Never reuse a summary
    // established under a different nested fn specialization.
    type_arguments: Option<Ref>,
    writable_slices: u64,
    requested: Option<Results>,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct Key {
    call: Call,
    flags: Facts,
}

#[derive(Clone, Copy)]
enum Summary {
    Checking { frame: usize },
    PreservesBorrows { flag_writes: u64, assumes: u128 },
}

#[derive(Default)]
struct ProofFrame {
    assumes: u128,
    expires: Vec<Key>,
}

#[derive(Default)]
pub(super) struct Helpers {
    summaries: HashMap<Key, Summary>,
    frames: Vec<ProofFrame>,
    // One lookup hint per signature. Every hit still checks the full key.
    flag_masks: HashMap<Call, u64>,
}

// Every helper body is entered through a checked, deeper expression/statement.
const _: () = assert!(values::NESTING_LIMIT < u128::BITS as usize);

impl Helpers {
    fn lookup(&self, key: Key) -> Option<(Summary, Facts)> {
        let entry = key.flags;
        let get = |flags| Some((*self.summaries.get(&Key { flags, ..key })?, flags));
        get(Facts::default()).or_else(|| get(entry)).or_else(|| {
            if entry.known() == 0 {
                return None;
            }
            let mask = *self.flag_masks.get(&key.call)?;
            get(entry.masked(mask))
        })
    }

    fn begin(&mut self, key: Key) {
        self.summaries.insert(
            key,
            Summary::Checking {
                frame: self.frames.len(),
            },
        );
        self.frames.push(ProofFrame::default());
    }

    fn depend_on(&mut self, assumes: u128) {
        if assumes != 0 {
            self.frames
                .last_mut()
                .expect("active recursive proof")
                .assumes |= assumes;
        }
    }

    fn finish(&mut self, key: Key, required: u64, writes: Option<u64>) {
        let frame = self.frames.pop().expect("active helper proof");
        let discharged = 1u128 << self.frames.len();
        let inherited = frame.assumes & !discharged;
        for key in frame.expires {
            if writes.is_none() {
                self.summaries.remove(&key);
            } else if let Some(Summary::PreservesBorrows { assumes, .. }) =
                self.summaries.get_mut(&key)
            {
                *assumes = (*assumes & !discharged) | inherited;
                if *assumes != 0 {
                    self.frames[assumes.ilog2() as usize].expires.push(key);
                }
            }
        }
        self.summaries.remove(&key);
        let Some(flag_writes) = writes else { return };
        // Completing the body discharges induction on its own returning calls.
        // All other hypotheses still have to be checked by their active callers.
        let assumes = frame.assumes & !(1u128 << self.frames.len());
        self.depend_on(assumes);
        let proven_key = Key {
            flags: key.flags.masked(required),
            ..key
        };
        if let std::collections::hash_map::Entry::Vacant(slot) = self.summaries.entry(proven_key) {
            slot.insert(Summary::PreservesBorrows {
                flag_writes,
                assumes,
            });
            if required != 0 {
                self.flag_masks.insert(key.call, required);
            }
            if assumes != 0 {
                // Reconcile the deepest dependency when that frame completes,
                // before its index can be reused.
                let deepest = assumes.ilog2() as usize;
                self.frames[deepest].expires.push(proven_key);
            }
        }
    }
}

impl Check<'_, '_> {
    pub(super) fn called_body(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Call" {
            return None;
        }
        let callee = Ref {
            node: s.role(at.node, "callee")?,
            ..at
        };
        self.known_procedure(callee, depth)
    }
    pub(super) fn known_procedure(&mut self, callee: Ref, depth: usize) -> Option<Ref> {
        if self.r.sources[callee.file].node(callee.node).kind == "Procedure" {
            return Some(callee);
        }
        if self.r.sources[callee.file].node(callee.node).kind=="Ident" {
            if let Some(Local::KnownCallback { binding, target }) =
                self.locals.get(self.r.sources[callee.file].text(callee.node))
            {
                return (self.r.symbol(callee)? == self.r.symbol(*binding)?).then_some(*target);
            }
        }
        let id = self.r.symbol(callee)?;
        let sym = &self.r.symbols[id];
        if self.local(callee, Local::Procedure) && (sym.immutable || sym.constant) {
            let value = sym.value?;
            if self.r.sources[sym.reference.file].node(value).kind == "Procedure" {
                return Some(Ref {
                    node: value,
                    ..sym.reference
                });
            }
        }
        let decl = self.shapes.procedure(callee, depth + 1)?;
        self.procedures.get(&decl).copied()
    }
    pub(super) fn string_result(&self, proc: Ref) -> bool {
        let s = &self.r.sources[proc.file];
        s.role(proc.node,"type").and_then(|sig|s.role(sig,"results")).is_some_and(|list|
            matches!(s.node(list).children.as_ref(),[f] if s.role(*f,"default").is_none() && s.group(*f,"attributes").is_empty()
                && s.group(*f,"names").iter().all(|n|s.names.get(s.node(*n).name)=="_")
                && s.role(*f,"type").is_some_and(|ty|self.r.native_builtin(Ref{node:ty,..proc},"string"))))
    }
    pub(super) fn static_result(&mut self, proc: Ref, depth: usize) -> bool {
        let s = &self.r.sources[proc.file];
        s.role(proc.node,"type").and_then(|sig|s.role(sig,"results")).is_some_and(|list|
            matches!(s.node(list).children.as_ref(),[field] if s.group(*field,"names").iter().all(|n|s.names.get(s.node(*n).name)=="_")
                && s.role(*field,"default").is_none() && s.group(*field,"attributes").is_empty()
                && s.role(*field,"type").is_some_and(|ty|s.node(ty).kind=="PointerType" && s.role(ty,"elem")
                    .is_some_and(|n|self.shapes.plain(Ref{node:n,..proc},depth+1)))))
    }

    pub(super) fn promoted_field(&self, at: Ref) -> bool {
        !self.promoted.is_empty()
            && self
                .r
                .symbol(at)
                .and_then(|i| self.r.symbols[i].projection.as_ref())
                .is_some_and(|p| {
                    self.promoted.contains(&p.owner)
                        && matches!(
                            self.locals
                                .get(self.r.sources[p.owner.file].text(p.owner.node)),
                            Some(Local::Borrow | Local::Scalar | Local::LiteralBool(..))
                        )
                })
    }

    pub(super) fn place(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let child = |key| s.role(at.node, key).map(|node| Ref { node, ..at });
        match s.node(at.node).kind.as_str() {
            "Ident" => match self.locals.get(s.text(at.node)) {
                Some(Local::Scalar | Local::Array | Local::StaticValue) => true,
                Some(Local::LiteralBool(..)) => self.literal_parameter(at).is_none(),
                _ => self.promoted_field(at),
            },
            "Deref" => child("expr").is_some_and(|v| {
                self.local(v, Local::Borrow)
                    || matches!(self.locals.get(s.text(v.node)), Some(Local::Element(_)))
                        && s.node(v.node).kind == "Ident"
            }),
            "Selector" => {
                self.plain_record_part(at, depth + 1)
                    || child("expr")
                        .is_some_and(|v| self.local(v, Local::Borrow) || self.place(v, depth + 1))
            }
            "Index" => {
                child("expr")
                    .is_some_and(|v| self.place(v, depth + 1) || self.local(v, Local::Borrow))
                    && child("index").is_some_and(|v| self.expr(v, depth + 1))
            }
            _ => false,
        }
    }

    pub(super) fn helper(&mut self, target: Ref, args: &[NodeId], site: Ref, depth: usize) -> bool {
        let ok = self.check_helper(target, args, site, depth, None);
        if ok { self.coverage.checked(site); }
        ok
    }
    pub(super) fn check_helper(&mut self, target: Ref, args: &[NodeId], site: Ref, depth: usize, requested: Option<Results>) -> bool {
        if !self.step(site, depth) {
            return false;
        }
        let s = &self.r.sources[target.file];
        let Some(sig) = s.role(target.node, "type") else {
            return false;
        };
        let Some(params) = s.role(sig, "params") else {
            return false;
        };
        let Some(body) = s.role(target.node, "body") else {
            return false;
        };
        if s.node(target.node).data["pure"] == true {
            return false;
        }
        let child = |node| Ref { node, ..target };
        let numeric = matches!(requested,Some(Results::Number|Results::InspectNumber));
        let mut bindings = Vec::new();
        let mut concrete = true;
        let mut checked_field = None;
        let mut type_arguments = None;
        let mut literal_inputs = Facts::default();
        let mut promoted = HashSet::new();
        let mut writable_slices = 0u64;
        let mut supplied = args.iter().copied().peekable();
        for &f in s.node(params).children.iter() {
            let default = s.role(f, "default");
            let annotation = s.role(f, "type");
            let Some(t) = annotation.or(default) else {
                return false;
            };
            // The dispatcher has checked arity, input storage and the join.
            // Keep the concrete payload identity in the summary key.
            if let Some(mode @ (Results::WorkerValue | Results::PoolTask(_))) = requested {
                let [name] = s.group(f,"names") else {return false};
                let kind = match mode {
                    Results::WorkerValue if values::number(self.r,child(t)) => Local::Scalar,
                    Results::PoolTask(record) if self.r.library_member(child(t),"core:thread").as_deref()==Some("Task") => Local::TaskData(record),
                    _ => return false,
                };
                bindings.push((s.text(*name),kind));
                continue;
            }
            // Validated automatic fields are supplied by the compiler. They
            // never consume a caller argument or evaluate a user default.
            if s.thor && crate::caller_metadata::automatic(s,f) {
                let [name]=s.group(f,"names") else {return false};
                let Some(value)=default else {return false};
                let kind=if s.text(value)=="#caller_location" { Local::CallerLocation } else { Local::Text };
                self.coverage.checked(child(value));
                bindings.push((s.text(*name),kind));
                continue;
            }
            // An explicit primitive type parameter has no runtime storage.
            // The body may use it as a numeric type, never as a value or a
            // reason to prune an arm. All substitution-dependent uses still
            // need their own proof.
            if s.node(t).kind == "TypeidType" && default.is_none() {
                let [formal] = s.group(f,"names") else {return false};
                let Some(node) = supplied.next() else {return false};
                if s.node(*formal).kind!="PolyType" || !s.group(f,"attributes").is_empty()
                    || s.node(f).data["using_field"]==true || s.node(f).data["variadic"]==true
                    || !values::number(self.r,Ref{node,..site}) {return false;}
                type_arguments = Some(site);
                bindings.push((s.text(*formal).trim_start_matches('$'), Local::NumericType));
                continue;
            }
            if numeric && s.thor && s.node(f).data["variadic"]==true && s.node(t).kind=="Ellipsis"
                && s.role(t,"expr").is_some_and(|id|self.r.logical_type(child(id)).is_some()) {
                let [formal]=s.group(f,"names") else{return false};
                let caller=&self.r.sources[site.file];
                if s.node(f).kind!="Field" || s.node(*formal).kind!="Ident"
                    || s.node(params).children.last()!=Some(&f) || default.is_some()
                    || s.node(f).data["using_field"]==true || !s.group(f,"attributes").is_empty()
                    || caller.node(site.node).spans.contains_key("ellipsis")
                    || !supplied.by_ref().all(|node|self.big_operand(Ref{node,..site},depth+1)) { return false; }
                bindings.push((s.text(*formal),Local::NumberArguments));
                continue;
            }
            let plain_default = default.is_some_and(|v| {
                let value = child(v);
                self.flag_decl(value).is_some()
                    || (annotation.is_some()
                        || matches!(s.node(v).kind.as_str(), "Literal" | "Compound")
                        || s.node(v).kind=="Ident" && values::constant(self.r,value).is_some()
                        || self.r.native_builtin(value, "true")
                        || self.r.native_builtin(value, "false"))
                        && self.shapes.literal(value, depth + 1)
            });
            if s.node(f).kind != "Field"
                || default.is_some() && !plain_default
                || !s.group(f, "attributes").is_empty()
                || s.node(f).data["variadic"] == true
            {
                return false;
            }
            let borrow = s.node(t).kind == "PointerType";
            concrete &= s.node(t).kind != "PolyType"
                && !s
                    .role(t, "elem")
                    .is_some_and(|v| s.node(v).kind == "PolyType");
            let file = borrow
                && s.role(t, "elem").is_some_and(|v| {
                    self.r.library_member(child(v), "core:os").as_deref() == Some("File")
                });
            let nested=if self.has_nested_arrays {
                if s.node(t).kind=="ArrayType" && s.node(t).op.is_empty() && s.role(t,"len").is_none(){
                    s.role(t,"elem").and_then(|n|self.nested_record_type(child(n),depth+1)).map(Local::NestedView)
                }else{self.nested_record_type(child(t),depth+1).map(Local::NestedRecord)}
            }else{None};
            // Only an explicitly logical Thor parameter has value-copy
            // semantics. A generic or native header is still just a borrow.
            let kind = if numeric && default.is_none() && s.thor && self.r.logical_type(child(t)).is_some() {
                Local::BorrowedLogical
            } else if numeric && default.is_none() && (s.node(t).kind=="PolyType" && s.role(t,"specialization").is_none()
                || self.r.logical_type(child(t)).is_some()) {Local::BorrowedBig}
            else if numeric && default.is_none() && self.r.native_builtin(child(t),"string") {Local::Text}
            else if requested == Some(Results::BufferText) {
                if s.node(t).kind!="ArrayType" || s.role(t,"len").is_some() || !s.node(t).op.is_empty()
                    || !s.role(t,"elem").is_some_and(|v|self.r.native_builtin(child(v),"byte")||self.r.native_builtin(child(v),"u8"))
                    || default.is_some() || args.len()!=1 {return false}
                Local::FormatBuffer
            } else if self.raylib && s.text(t).rsplit('.').next()==Some("Image") && self.r.library_member(child(t),"vendor:raylib").as_deref()==Some("Image") {Local::BorrowedImage}
            else if self.raylib && matches!(s.text(t).rsplit('.').next(),Some("RenderTexture2D"|"RenderTexture"))
                && matches!(self.r.library_member(child(t),"vendor:raylib").as_deref(),Some("RenderTexture2D"|"RenderTexture")) {Local::BorrowedTarget}
            else if let Some(kind)=nested {kind}
            else if file {
                Local::BorrowedFile
            } else if borrow {
                if !s.role(t, "elem").is_some_and(|v| {
                    self.shapes.plain(child(v), depth + 1)
                        || s.node(v).kind == "PolyType" && s.role(v, "specialization").is_none()
                }) {
                    let Some(elem) = s.role(t, "elem").map(child) else {
                        return false;
                    };
                    if !self.zero_record(elem, depth + 1) {
                        return false;
                    }
                    Local::RecordBorrow(elem)
                } else {
                    Local::Borrow
                }
            } else if self.flat_slice_type(child(t), depth + 1) {
                Local::Table
            } else if s.node(t).kind == "ArrayType" && s.node(t).op.is_empty()
                && s.role(t, "len").is_none() && default.is_none()
                && self.active_types.is_none() {
                // Only specialize direct calls with one resolved call plan.
                // The site becomes part of the cache key before lookup.
                let Some(elem) = s.role(t, "elem") else { return false };
                let Some(plan) = self.shapes.specialization(target, site) else { return false };
                if !arrays::numeric_binding(self.r, child(elem), &plan) { return false; }
                type_arguments = Some(site);
                if s.node(elem).kind == "PolyType" {
                    bindings.push((s.names.get(s.node(elem).name), Local::NumericType));
                }
                Local::Table
            } else if s.node(t).kind == "PolyType" {
                if let Some(v) = s.role(t, "specialization") {
                    if !values::number(self.r, child(v)) {
                        return false;
                    }
                    bindings.push((s.names.get(s.node(t).name), Local::NumericType));
                }
                Local::Scalar
            } else if self.raylib && self.r.native_builtin(child(t), "cstring") {
                Local::BorrowedCstring
            } else if annotation.is_none() && plain_default
                || self.shapes.plain(child(t), depth + 1)
            {
                Local::Scalar
            } else if self.aggregate_definition(child(t), depth + 1).is_some()
                && self.zero_record(child(t), depth + 1)
            {
                Local::RecordParam(child(t))
            } else {
                return false;
            };
            // A boolean literal, including one passed on through a verified
            // parameter, specializes guards and forms part of the cache key.
            let binding =
                |check: &Self, name: NodeId, actual: Ref, index: usize, facts: &mut Facts| {
                    if kind != Local::Scalar || index >= u64::BITS as usize {
                        return kind;
                    }
                    let value = if check.r.native_builtin(actual, "true") {
                        true
                    } else if check.r.native_builtin(actual, "false") {
                        false
                    } else if let Some(value) = check.literal_parameter(actual) {
                        value
                    } else {
                        return kind;
                    };
                    if !(check.r.native_builtin(child(t), "bool")
                        || annotation.is_none()
                            && (check.r.native_builtin(child(t), "true")
                                || check.r.native_builtin(child(t), "false")
                                || check.flag_decl(child(t)).is_some()))
                    {
                        return kind;
                    }
                    facts.assume(1 << index, value);
                    Local::LiteralBool(name, value)
                };
            for name in s.group(f, "names") {
                let caller = &self.r.sources[site.file];
                // Skip literal defaults omitted before a named argument. Keep
                // evaluation of all supplied arguments in their source order.
                let Some(argument) = supplied.next_if(|arg| {
                    caller.node(*arg).kind != "FieldValue"
                        || caller
                            .role(*arg, "field")
                            .is_some_and(|n| caller.text(n) == s.text(*name))
                }) else {
                    if let Some(init) = default.filter(|_| plain_default && kind == Local::Scalar) {
                        let local = binding(
                            self,
                            *name,
                            child(init),
                            bindings.len(),
                            &mut literal_inputs,
                        );
                        bindings.push((s.text(*name), local));
                        continue;
                    }
                    return false;
                };
                let arg = if caller.node(argument).kind == "FieldValue" {
                    if !caller
                        .role(argument, "field")
                        .is_some_and(|n| caller.text(n) == s.text(*name))
                    {
                        return false;
                    }
                    let Some(v) = caller.role(argument, "value") else {
                        return false;
                    };
                    v
                } else {
                    argument
                };
                let actual = Ref { node: arg, ..site };
                let valid = if matches!(kind, Local::BorrowedBig | Local::BorrowedLogical) {self.live_number(actual,depth+1)}
                else if kind==Local::Text {self.static_text(actual,depth+1)}
                else if kind==Local::FormatBuffer {self.reserved_buffer(actual,depth+1)} else if kind==Local::BorrowedImage {self.local(actual,Local::LiveImage)||self.local(actual,Local::BorrowedImage)} else if kind==Local::BorrowedTarget {self.local(actual,Local::LiveTarget)||self.local(actual,Local::BorrowedTarget)}
                else if let Local::NestedView(elem)=kind {self.nested_view(actual,depth+1)==Some(elem)}
                else if let Local::NestedRecord(elem)=kind {self.nested_actual(actual,depth+1)==Some(elem)}
                else if matches!(kind, Local::RecordBorrow(_)) {
                    self.record_borrow(actual).is_some()
                        || caller.node(arg).kind == "Unary"
                            && caller.node(arg).op == "&"
                            && caller.role(arg, "expr").is_some_and(|node| {
                                self.rooted_place(Ref { node, ..site }, depth + 1)
                            })
                } else if matches!(kind, Local::RecordParam(_)) {
                    self.record_part(actual, depth + 1).is_some()
                } else if file {
                    self.live_file(actual)
                } else if borrow {
                    self.local(actual, Local::Borrow)
                        || caller.node(arg).kind == "Unary"
                            && caller.node(arg).op == "&"
                            && caller
                                .role(arg, "expr")
                                .is_some_and(|node| self.place(Ref { node, ..site }, depth + 1))
                } else if kind == Local::Table {
                    self.live_flat_slice(actual, depth + 1) || self.shapes.table(actual, depth + 1)
                } else if kind == Local::BorrowedCstring {
                    self.borrowed_cstring(actual, depth + 1)
                } else {
                    self.read_argument(actual, depth + 1)
                };
                if !valid || s.node(*name).kind != "Ident" {
                    return false;
                }
                if s.node(f).data["using_field"] == true {
                    if !matches!(kind, Local::Borrow | Local::Scalar | Local::RecordParam(_))
                        || s.node(t).kind == "PolyType"
                    {
                        return false;
                    }
                    promoted.insert(child(*name));
                }
                let mut local = binding(self, *name, actual, bindings.len(), &mut literal_inputs);
                if kind == Local::Table && bindings.len()<64 && self.copy_destination(actual,depth+1) {
                    writable_slices |= 1 << bindings.len();
                    local = Local::WritableTable;
                }
                if let Local::RecordParam(ty) = kind {
                    if checked_field.is_none() {
                        if let Some(field) = self
                            .guard_field(actual, site, depth + 1)
                            .filter(|_| self.read_only_record_body(target, depth + 1))
                        {
                            checked_field = Some((bindings.len(), field));
                            local = Local::RefinedRecord(ty, field);
                        }
                    }
                }
                bindings.push((s.text(*name), local));
            }
        }
        if supplied.next().is_some() {
            return false;
        }
        // A result is either reference-free or the named byte owner with a status.
        // A borrowed parameter or a view cannot cross this return boundary.
        let mut result_kind = if requested==Some(Results::InspectNumber) {Results::InspectNumber} else {Results::None};
        if let Some(results) = s.role(sig, "results") {
            if let Some(mode @ (Results::Tuple { .. } | Results::FreshSlice | Results::FreshMap | Results::Number)) = requested {
                result_kind = mode;
            } else if self.static_result(target, depth + 1) {
                result_kind = Results::StaticPointer;
            } else if self.string_result(target) {
                result_kind = if requested == Some(Results::BufferText) {Results::BufferText} else {Results::OwnedString};
            } else if let Some((bytes, status)) = self.byte_result_names(target) {
                bindings.extend([
                    (s.text(bytes), Local::ResultBytes),
                    (s.text(status), Local::ReadError),
                ]);
                result_kind = Results::BytesAndError;
            } else {
                let mut count = 0;
                let mut named = true;
                for &f in s.node(results).children.iter() {
                    if s.node(f).kind != "Field"
                        || !s.group(f, "attributes").is_empty()
                        || !s
                            .role(f, "default")
                            .is_none_or(|v| self.shapes.literal(child(v), depth + 1))
                        || !s.role(f, "type").map_or_else(
                            || s.role(f, "default").is_some(),
                            |v| {
                                self.shapes.plain(child(v), depth + 1)
                                    || bindings.contains(&(s.text(v), Local::NumericType))
                            },
                        )
                    {
                        return false;
                    }
                    let names = s.group(f, "names");
                    named &= !names.is_empty();
                    count += names.len().max(1);
                    for &name in names {
                        // Odin puts a synthetic underscore at the start of an
                        // unnamed result type. Its source span is not a binding.
                        if s.names.get(s.node(name).name) == "_" {
                            named = false;
                        } else {
                            bindings.push((s.text(name), Local::Scalar));
                        }
                    }
                }
                result_kind = Results::Values { count, named };
            }
        }
        // Only try the private, join-before-return rule after checking
        // actual arguments. A textual hit just selects the proof attempt.
        if requested.is_none() && s.thor && s.text(body).contains("partition")
            && self.closed_partition(target, depth + 1)
        {
            return true;
        }
        let entry = self.flags.facts;
        let key = Key {
            call: Call {
                target,
                window: self.window,
                literal_inputs,
                checked_field,
                type_arguments,
                writable_slices,
                requested,
            },
            flags: entry,
        };
        if let Some((summary, required)) = self.helpers.lookup(key) {
            self.flags.required |= required.known();
            let frame = match summary {
                Summary::Checking { frame } => frame,
                Summary::PreservesBorrows {
                    flag_writes,
                    assumes,
                } => {
                    self.helpers.depend_on(assumes);
                    self.flags.invalidate(flag_writes);
                    return true;
                }
            };
            // Induction over returning calls: the pending body must still
            // establish the same phase and a live, nonescaping borrow on
            // every path. The recursive call promises nothing about flags.
            let scalar_recursion = self.active_helper == Some((target, self.window))
                && matches!(result_kind, Results::Values { .. })
                && bindings
                    .iter()
                    .all(|(_, kind)| matches!(kind, Local::Scalar | Local::LiteralBool(..)));
            let board_recursion = concrete
                && matches!(result_kind, Results::None | Results::Values { .. })
                && bindings
                    .iter()
                    .any(|(_, kind)| matches!(kind, Local::Borrow | Local::RecordBorrow(_)))
                && bindings.iter().all(|(_, kind)| {
                    matches!(
                        kind,
                        Local::Scalar
                            | Local::LiteralBool(..)
                            | Local::Borrow
                            | Local::RecordBorrow(_)
                    )
                });
            if scalar_recursion || board_recursion {
                self.helpers.depend_on(1u128 << frame);
                self.flags.invalidate(u64::MAX);
                return true;
            }
            self.note(site,"This recursive call needs a proven plain-value or nonescaping borrow contract and a matching window phase.");
            return false;
        }
        if procedure_directive(s.text(target.node)) {
            return false;
        }
        let types = type_arguments.and_then(|call|self.shapes.specialization(target,call));
        let previous_types = std::mem::replace(&mut self.active_types,types);
        let outer_required = std::mem::take(&mut self.flags.required);
        let previous_writes = std::mem::take(&mut self.flags.writes);
        self.helpers.begin(key);
        let locals = std::mem::take(&mut self.locals);
        let names = std::mem::take(&mut self.declared);
        let deferred = std::mem::take(&mut self.deferred);
        let previous_projections = std::mem::replace(&mut self.promoted, promoted);
        let previous_loops = std::mem::take(&mut self.loop_phases);
        let used_ray = std::mem::take(&mut self.using_ray);
        let previous_switch = self.switch_phase.take();
        let previous = std::mem::replace(&mut self.returns, result_kind);
        let previous_active = self.active_helper.replace((target, self.window));
        let was_helper = std::mem::replace(&mut self.in_helper, true);
        let detailed = !self.calls.is_empty();
        if detailed {
            self.calls.push(target);
        }
        let ok = bindings
            .into_iter()
            .all(|(name, kind)| self.bind(name, kind))
            && self.scoped_stmt(child(body), depth + 1);
        if !ok {
            self.note(
                child(body),
                "The helper body did not establish the storage and control-flow conditions required at return.",
            );
        }
        if detailed {
            self.calls.pop();
        }
        self.active_helper = previous_active;
        self.active_types = previous_types;
        self.promoted = previous_projections;
        self.switch_phase = previous_switch;
        self.using_ray = used_ray;
        self.loop_phases = previous_loops;
        self.in_helper = was_helper;
        self.returns = previous;
        self.locals = locals;
        self.declared = names;
        self.deferred = deferred;
        self.fallthrough = true;
        let writes = self.flags.writes;
        self.flags.facts = entry;
        self.flags.invalidate(writes);
        self.flags.writes |= previous_writes;
        let required = self.flags.required & entry.known();
        self.flags.required = outer_required | required;
        if ok { self.coverage.checked(target); }
        self.helpers.finish(key, required, ok.then_some(writes));
        ok
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(node: usize) -> Key {
        Key {
            call: Call {
                target: Ref {
                    file: 0,
                    node: NodeId(node),
                },
                window: Window::Cold,
                literal_inputs: Facts::default(),
                checked_field: None,
                type_arguments: None,
                writable_slices: 0,
                requested: None,
            },
            flags: Facts::default(),
        }
    }

    #[test]
    fn conditional_proofs_expire_on_the_deepest_dependency() {
        let (outer, inner, leaf, sibling) = (key(0), key(1), key(2), key(3));
        for inner_returns in [false, true] {
            let mut helpers = Helpers::default();
            helpers.begin(outer);
            helpers.begin(inner);
            helpers.begin(leaf);
            helpers.depend_on(0b11);
            helpers.finish(leaf, 0, Some(7));
            helpers.begin(sibling);
            let Some((
                Summary::PreservesBorrows {
                    flag_writes,
                    assumes,
                },
                _,
            )) = helpers.lookup(leaf)
            else {
                panic!("checked leaf should be available to its sibling")
            };
            assert_eq!((flag_writes, assumes), (7, 0b11));
            helpers.depend_on(assumes);
            helpers.finish(sibling, 0, Some(flag_writes));
            helpers.finish(inner, 0, inner_returns.then_some(7));
            assert_eq!(helpers.lookup(leaf).is_some(), inner_returns);
            assert_eq!(helpers.lookup(sibling).is_some(), inner_returns);
            assert_eq!(helpers.lookup(inner).is_some(), inner_returns);
            helpers.begin(key(4)); // reuses the former inner frame number
            assert_eq!(helpers.lookup(leaf).is_some(), inner_returns);
            helpers.finish(key(4), 0, Some(0));
            helpers.finish(outer, 0, None);
            assert!(helpers.lookup(leaf).is_none());
            assert!(helpers.lookup(sibling).is_none());
            assert!(helpers.lookup(inner).is_none());
            assert!(helpers.lookup(outer).is_none());
            assert!(helpers.lookup(key(4)).is_some());
        }
    }

    #[test]
    fn completed_induction_reuses_only_sufficient_entry_facts() {
        let mut k = key(0);
        k.flags.assume(1, true);
        k.flags.assume(2, false);
        let mut h = Helpers::default();
        h.begin(k);
        h.depend_on(1); // induction on this frame only
        h.finish(k, 1, Some(4));
        let mut changed = key(0);
        changed.flags.assume(1, true);
        changed.flags.assume(2, true);
        assert!(matches!(
            h.lookup(changed),
            Some((
                Summary::PreservesBorrows {
                    flag_writes: 4,
                    assumes: 0
                },
                _
            ))
        ));
        assert!(h.lookup(key(0)).is_none());
        let mut opposite = key(0);
        opposite.flags.assume(1, false);
        assert!(h.lookup(opposite).is_none());
        changed.call.literal_inputs.assume(1, true);
        assert!(h.lookup(changed).is_none());
        changed.call.literal_inputs = Facts::default();
        changed.call.window = Window::Ready;
        assert!(h.lookup(changed).is_none());
    }
}
