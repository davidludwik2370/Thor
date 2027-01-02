//! A local dynamic array of reference-free elements can be treated as one
//! exclusive owner. The header never becomes a value expression. Only checked
//! element access, iteration and specific builtin operations may inspect it.
use super::*;
use crate::semantics::{Substitutions, Type};

// Generic storage contracts are reusable only for the compiler's exact
// specialization. Do not turn a checked int instance into a slice proof.
pub(super) fn numeric_binding(r: &Resolver<'_>, ty: Ref, bindings: &Substitutions) -> bool {
    let s = &r.sources[ty.file];
    !bindings.is_empty()
        && matches!(s.node(ty.node).kind.as_str(), "Ident" | "PolyType")
        && matches!(r.bound_type(ty, bindings),
            Some(Type::Scalar {name, ..}) if matches!(name.as_str(), "int" | "uint" | "bool" | "byte" | "rune" |
                "f32" | "f64" | "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64"))
}

fn slice_binding(r: &Resolver<'_>, ty: Ref, bindings: &Substitutions) -> bool {
    let s = &r.sources[ty.file];
    if bindings.is_empty() { return false; }
    // []$T specializes the element, whereas $T can specialize the header.
    // Neither licenses a slice of references.
    if s.node(ty.node).kind == "ArrayType" && s.node(ty.node).op.is_empty()
        && s.role(ty.node, "len").is_none() {
        return s.role(ty.node, "elem").is_some_and(|node|
            numeric_binding(r, Ref { node, ..ty }, bindings));
    }
    matches!(s.node(ty.node).kind.as_str(), "Ident" | "PolyType")
        && matches!(r.bound_type(ty, bindings), Some(Type::Slice(elem)) if elem.numeric())
}

impl Check<'_, '_> {
    pub(super) fn owned_array_type(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "DynamicArrayType"
            && s.node(at.node).op.is_empty()
            && s.role(at.node, "capacity").is_none()
            && s.role(at.node, "elem")
                .is_some_and(|node| self.shapes.plain(Ref { node, ..at }, depth + 1))
    }

    pub(super) fn copy_destination(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let base = if s.node(at.node).kind == "Slice" {
            if !self.live_flat_slice(at,depth+1) {return false;}
            let Some(node)=s.role(at.node,"expr") else {return false};
            Ref{node,..at}
        } else { at };
        self.local(base,Local::WritableTable) || self.view(base,true)
            || (self.local(base,Local::SliceOwner) || self.local(base,Local::Array)
                || self.local(base,Local::ArrayOwner))
                && self.r.symbol(base).is_some_and(|i| !self.r.symbols[i].immutable && !self.r.symbols[i].constant)
    }

    pub(super) fn callback_type(&mut self, mut ty: Ref, mut depth: usize) -> bool {
        while self.step(ty,depth) {
            let s=&self.r.sources[ty.file];
            match s.node(ty.node).kind.as_str() {
                "ProcedureType" => return s.node(ty.node).data["pure_type"]!=true,
                "HelperType" => {
                    let Some(id)=s.role(ty.node,"expr") else {return false};
                    ty.node=id;
                }
                "Ident" => {
                    let Some(next)=values::constant(self.r,ty) else {return false};
                    ty=next;
                }
                _=>return false,
            }
            depth+=1;
        }
        false
    }

    pub(super) fn fresh_owner(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        // #runtime only selects the evaluation phase. Use the inner call's
        // actual arguments and specialization, never the wrapper as proof.
        if s.thor && s.node(at.node).kind == "Runtime" && self.step(at, depth) {
            let call = Ref { node: s.role(at.node, "expr")?, ..at };
            let proc = self.called_body(call, depth + 1)?;
            if self.r.sources[proc.file].node(proc.node).data["pure"] != true {
                return None;
            }
            let owner = self.checked_fn_call(proc, call, depth + 1, true)?;
            self.coverage.checked(at);
            return Some(owner);
        }
        let proc = self.called_body(at, depth + 1)?;
        if self.r.sources[proc.file].node(proc.node).data["pure"] != true {
            if let Some(owner) = self.permuted_result(proc, at, depth + 1) {
                return Some(owner);
            }
            if self.fresh_slice_result(proc,depth+1) && self.check_helper(proc,s.group(at.node,"args"),at,depth+1,Some(Results::FreshSlice)) {
                self.coverage.checked(at);
                return Some(Local::SliceOwner);
            }
            return (self.string_result(proc)
                && self.helper(proc, s.group(at.node, "args"), at, depth + 1))
            .then_some(Local::OwnedText);
        }
        self.checked_fn_call(proc, at, depth, true)
    }

    pub(super) fn flat_slice_type(&mut self, ty: Ref, depth: usize) -> bool {
        let s = &self.r.sources[ty.file];
        if s.node(ty.node).kind == "Ident" {
            return values::constant(self.r, ty).is_some_and(|t| self.step(ty, depth)
                && self.flat_slice_type(t, depth + 1));
        }
        s.node(ty.node).kind == "ArrayType"
            && s.node(ty.node).op.is_empty()
            && s.role(ty.node, "len").is_none()
            && s.role(ty.node, "elem")
                .is_some_and(|node| self.shapes.plain(Ref { node, ..ty }, depth + 1))
    }

    pub(super) fn pure_callback_signature(&mut self, ty: Ref, depth: usize) -> Option<Ref> {
        let (sig, array) =
            values::callback_shape(self.r, ty, depth, |a, d| self.step(a, d).then_some(()).ok_or(()))
                .ok()??;
        (array.is_none() && self.r.sources[sig.file].node(sig.node).data["pure_type"] == true).then_some(sig)
    }

    // This local can only be populated by a checked function. Checking each
    // write (including writes in both branches) avoids enumerating histories.
    // It is usable as a fn argument, never as an arbitrary scalar or address.
    pub(super) fn pure_callback_input(
        &mut self,
        arg: Ref,
        signature: Ref,
        context: &Substitutions,
        depth: usize,
    ) -> bool {
        if !self.step(arg, depth) {
            return false;
        }
        let s = &self.r.sources[arg.file];
        if s.node(arg.node).kind == "Ident"
            && matches!(self.locals.get(s.text(arg.node)), Some(Local::PureCallback(_)))
        {
            return true;
        }
        let Some(proc) = self.known_procedure(arg, depth + 1) else {
            return false;
        };
        let src = &self.r.sources[proc.file];
        if src.node(proc.node).data["pure"] != true {
            return false;
        }
        let Some(proofs) = self.proofs else { return false };
        if proofs.checked_monomorphic(proc) {
            return true;
        }
        let Some(instances) = proofs.instances.get(&proc) else {
            return false;
        };
        let Some(node) = src.role(proc.node, "type") else {
            return false;
        };
        self.shapes
            .callback_bindings(signature, Ref { node, ..proc }, context)
            .is_some_and(|bindings| instances.contains(&bindings))
    }

    fn checked_bindings(&mut self, proc: Ref, at: Ref) -> Option<Substitutions> {
        let instances = self.proofs?.instances.get(&proc)?;
        let bindings = if instances.iter().any(|b| b.is_empty()) {
            Substitutions::new()
        } else {
            let plan = self.shapes.specialization_in(proc, at, self.active_types.as_ref()).or_else(|| {
                // A local, non-generic fn may capture type parameters from
                // its immediately enclosing generic procedure. Only reuse
                // that exact environment, never guess from available proofs.
                let (parent, _) = self.active_helper?;
                let source = &self.r.sources[proc.file];
                if parent.file != proc.file
                    || source
                        .ancestors(proc.node)
                        .find(|&n| source.node(n).kind == "Procedure")
                        != Some(parent.node)
                {
                    return None;
                }
                let sig = source.role(proc.node, "type")?;
                if source
                    .descendants(sig)
                    .any(|n| source.node(n).kind == "PolyType")
                {
                    return None;
                }
                self.active_types.clone()
            })?;
            if !instances.contains(&plan) {
                return None;
            }
            plan
        };
        Some(bindings)
    }

    // A checked function returns independent owners, in result order. Reuse
    // only a proved specialization and only for flat, individually tracked
    // buffers. Never turn an unrecognized position into a scalar.
    pub(super) fn checked_owner_tuple(
        &mut self, value: Ref, count: usize, depth: usize,
    ) -> Option<Vec<Local>> {
        let s = &self.r.sources[value.file];
        let at = if s.thor && s.node(value.node).kind == "Runtime" {
            Ref { node: s.role(value.node, "expr")?, ..value }
        } else {
            value
        };
        if s.node(at.node).kind != "Call" || s.node(at.node).spans.contains_key("ellipsis") {
            return None;
        }
        let proc = self.called_body(at, depth + 1)?;
        let src = &self.r.sources[proc.file];
        if src.node(proc.node).data["pure"] != true {
            return None;
        }
        let sig = src.role(proc.node, "type")?;
        let results = src.role(sig, "results")?;
        if procedure_directive(src.text(sig)) || src.node(results).children.is_empty() {
            return None;
        }
        let bindings = self.checked_bindings(proc, at)?;
        let mut layout = Vec::new();
        for &field in src.node(results).children.iter() {
            if !self.step(Ref { node: field, ..proc }, depth + 1)
                || src.node(field).kind != "Field" || src.role(field, "default").is_some()
                || !src.group(field, "attributes").is_empty()
                || src.node(field).data["using_field"] == true
                || src.node(field).data["variadic"] == true
            {
                return None;
            }
            let ty = Ref { node: src.role(field, "type")?, ..proc };
            let kind = if self.flat_slice_type(ty, depth + 1) || slice_binding(self.r, ty, &bindings) {
                Local::SliceOwner
            } else if self.shapes.plain(ty, depth + 1) || numeric_binding(self.r, ty, &bindings) {
                Local::Scalar
            } else {
                return None;
            };
            let width = src.group(field, "names").len().max(1);
            if width > count - layout.len() { return None; }
            layout.resize(layout.len() + width, kind);
        }
        if layout.len() != count || !layout.contains(&Local::SliceOwner) {
            return None;
        }
        let params = src.role(sig, "params")?;
        let args = s.group(at.node, "args");
        // Reordering is harmless for local identifiers. Expressions with
        // effects still need a separate proof in source evaluation order.
        if args.iter().any(|&n| s.node(n).kind == "FieldValue") {
            let mut named = HashMap::new();
            for &arg in args {
                if !self.step(Ref { node: arg, ..at }, depth + 1)
                    || s.node(arg).kind != "FieldValue"
                {
                    return None;
                }
                let field = s.role(arg, "field")?;
                let value = s.role(arg, "value")?;
                if s.node(field).kind != "Ident" || s.node(value).kind != "Ident"
                    || !self.locals.contains_key(s.text(value))
                {
                    return None;
                }
                let previous = named.insert(s.text(field), value);
                if previous.is_some() { return None; }
            }
            let mut ordered = Vec::with_capacity(args.len());
            for &field in src.node(params).children.iter() {
                for &name in src.group(field, "names") {
                    ordered.push(named.remove(src.text(name))?);
                }
            }
            if !named.is_empty() { return None; }
            self.checked_inputs(proc, at, depth, &bindings, params, &ordered)?;
        } else {
            self.checked_inputs(proc, at, depth, &bindings, params, args)?;
        }
        self.coverage.checked(at);
        if at != value { self.coverage.checked(value); }
        Some(layout)
    }

    // A strict proof covers the body for live inputs and transfers an owner
    // on normal return. It does not prove termination or the result extent.
    pub(super) fn checked_fn_call(
        &mut self,
        proc: Ref,
        at: Ref,
        depth: usize,
        owner: bool,
    ) -> Option<Local> {
        let bindings = self.checked_bindings(proc, at)?;
        let src = &self.r.sources[proc.file];
        let Some(sig) = src.role(proc.node, "type") else {
            return None;
        };
        let (Some(params), Some(results)) = (src.role(sig, "params"), src.role(sig, "results"))
        else {
            return None;
        };
        let [result] = src.node(results).children.as_ref() else {
            return None;
        };
        if procedure_directive(src.text(sig))
            || src.group(*result, "names").len() > 1
            || src.role(*result, "default").is_some()
            || !src.group(*result, "attributes").is_empty()
        {
            return None;
        }
        let Some(node) = src.role(*result, "type") else {
            return None;
        };
        let ty = Ref { node, ..proc };
        let result = if owner && self.owned_array_type(ty, depth + 1) {
            Local::ArrayOwner
        } else if owner
            && (self.flat_slice_type(ty, depth + 1) || slice_binding(self.r, ty, &bindings))
        {
            Local::SliceOwner
        } else if owner && self.r.native_builtin(ty, "string") {
            Local::OwnedText
        } else if owner
            && src.node(ty.node).kind == "Ident"
            && !values::number(self.r, ty)
            && !numeric_binding(self.r, ty, &bindings)
        {
            self.owned_fields(ty, at, depth + 1)
                .or_else(|| self.destroyed_record(ty, at, depth + 1))?
        } else if !owner
            && (self.shapes.plain(ty, depth + 1) || numeric_binding(self.r, ty, &bindings))
        {
            Local::Scalar
        } else {
            return None;
        };
        let args = self.r.sources[at.file].group(at.node, "args");
        self.checked_inputs(proc, at, depth, &bindings, params, args)?;
        Some(result)
    }

    fn checked_inputs(
        &mut self, proc: Ref, at: Ref, depth: usize, bindings: &Substitutions, params: NodeId,
        supplied: &[NodeId],
    ) -> Option<()> {
        let src = &self.r.sources[proc.file];
        let mut args = supplied.iter();
        for &field in src.node(params).children.iter() {
            if crate::caller_metadata::automatic(src, field) && src.thor {
                self.coverage.checked(Ref {
                    node: src.role(field, "default")?,
                    ..proc
                });
                continue;
            }
            if src.node(field).kind != "Field"
                || src.node(field).data["variadic"] == true
                || src.role(field, "default").is_some()
                || !src.group(field, "attributes").is_empty()
            {
                return None;
            }
            let Some(node) = src.role(field, "type") else {
                return None;
            };
            let ty = Ref { node, ..proc };
            let plain = self.shapes.plain(ty, depth + 1) || numeric_binding(self.r, ty, bindings);
            let slice = !plain
                && (self.flat_slice_type(ty, depth + 1) || slice_binding(self.r, ty, bindings));
            for &formal in src.group(field, "names") {
                let Some(&node) = args.next() else {
                    return None;
                };
                let arg = Ref { node, ..at };
                if src.node(ty.node).kind == "TypeidType"
                    && src.node(formal).kind == "PolyType"
                    && values::number(self.r, arg)
                    && numeric_binding(
                        self.r,
                        Ref {
                            node: formal,
                            ..proc
                        },
                        bindings,
                    )
                {
                    continue;
                }
                if !(plain && self.required_expr(arg, depth + 1)
                    || slice
                        && (self.live_flat_slice(arg, depth + 1)
                            || self.constant_slice_input(arg, depth + 1)
                            || self.materialized_field(arg, true, depth + 1))
                    || self.r.native_builtin(ty, "string") && self.text_value(arg, depth + 1)
                    || self
                        .pure_callback_signature(ty, depth + 1)
                        .is_some_and(|sig| {
                            self.pure_callback_input(arg, sig, bindings, depth + 1)
                        }))
                {
                    return None;
                }
            }
        }
        args.next().is_none().then_some(())
    }

    // A resolved constant table supplies a live borrow to a checked fn.
    // Do not extend general place, mutation or ownership rights. In
    // particular a runtime immutable binding may hold a stale view.
    fn constant_slice_input(&mut self, at: Ref, depth: usize) -> bool {
        values::constant(self.r, at).is_some() && self.shapes.table(at, depth)
    }

    pub(super) fn live_flat_slice(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        (self.local(at, Local::LiteralColumn) && self.shapes.table(at, depth + 1)
            || self.local(at, Local::Table)
            || s.node(at.node).kind == "Compound" && self.shapes.table(at, depth + 1)
            || self.view(at, false) || self.local(at, Local::SliceOwner) || self.local(at, Local::ArenaSlice))
            || s.node(at.node).kind == "Slice"
                && s.role(at.node, "expr").is_some_and(|node| {
                    let base = Ref { node, ..at };
                    self.local(base, Local::ArrayOwner)
                        || self.local(base, Local::SliceOwner)
                        || self.local(base, Local::ArenaSlice)
                        || self.local(base, Local::Array)
                        || self.local(base, Local::Buffer)
                        || self.local(base, Local::Table)
                        || self.view(base, false)
                })
                && ["low", "high"].iter().all(|role| {
                    s.role(at.node, role)
                        .is_none_or(|node| self.expr(Ref { node, ..at }, depth + 1))
                })
    }

    pub(super) fn array_in_range(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        self.loop_phases.iter().any(|(scope, _)| {
            scope.file == at.file
                && s.node(scope.node).kind == "Range"
                && s.role(scope.node, "expr")
                    .is_some_and(|v| s.text(v) == s.text(at.node))
        })
    }

    pub(super) fn array_op(&mut self, at: Ref, callee: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let args = s.group(at.node, "args");
        let name = s.text(callee.node);
        if let [a, b] = args {
            if s.node(*a).op == "&" && s.node(*b).op == "&" {
                let owner = Ref {
                    node: s.role(*a, "expr")?,
                    ..at
                };
                if (self.local(owner, Local::PointerQueue)
                    || matches!(self.record_queue(owner), Some((_, false))))
                    && self.exchange_body(callee, depth + 1)
                {
                    return Some(self.queue_operation(at, owner, "swap", &args[1..], depth));
                }
            }
        }
        if !matches!(
            name,
            "len" | "cap" | "append" | "clear" | "resize" | "unordered_remove"
        ) || !self.r.native_builtin(callee, name)
        {
            return None;
        }
        let (&first, rest) = args.split_first()?;
        let child = |node| Ref { node, ..at };
        if name == "cap" {
            return (self.local(child(first), Local::ArrayOwner) && rest.is_empty()).then_some(true);
        }
        if name == "len" {
            return (self.local(child(first), Local::ArrayOwner)
                || self.local(child(first), Local::PointerQueue)
                || self.record_queue(child(first)).is_some()
                || self.local(child(first), Local::SliceOwner)
                || self.local(child(first), Local::ArenaSlice))
            .then_some(rest.is_empty());
        }
        if s.node(first).kind != "Unary" || s.node(first).op != "&" {
            return None;
        }
        let owner = child(s.role(first, "expr")?);
        if matches!(self.record_queue(owner), Some((_, false))) && name == "append" {
            return Some(
                !self.array_in_range(owner)
                    && matches!(rest,[v] if self.root_pointer(child(*v),depth+1)),
            );
        }
        if self.local(owner, Local::PointerQueue)
            || matches!(self.record_queue(owner), Some((_, false)))
        {
            return Some(self.queue_operation(at, owner, name, rest, depth));
        }
        if !self.local(owner, Local::ArrayOwner) {
            return None;
        }
        if !s
            .node(at.node)
            .parent
            .is_some_and(|p| s.node(p).kind == "ExpressionStatement")
        {
            return Some(false);
        }
        if !self.permits_view_invalidation(owner,at,depth+1) {return Some(false)}
        if self.array_in_range(owner) {
            // The range continues to use its original backing storage. Only
            // a checked unordered removal followed immediately by a break from
            // this very range may shorten it. No other active iteration shares it.
            let terminal = || {
                let stmt = s.node(at.node).parent?;
                let block = s.node(stmt).parent?;
                let next = s
                    .node(block)
                    .children
                    .iter()
                    .skip_while(|n| **n != stmt)
                    .nth(1)?;
                let target = s.ancestors(*next).find(|n| {
                    matches!(
                        s.node(*n).kind.as_str(),
                        "Range" | "For" | "Switch" | "TypeSwitch" | "Procedure"
                    )
                })?;
                let mut same = self.loop_phases.iter().filter(|(scope, _)| {
                    scope.file == at.file
                        && s.node(scope.node).kind == "Range"
                        && s.role(scope.node, "expr")
                            .is_some_and(|n| s.text(n) == s.text(owner.node))
                });
                Some(
                    s.node(stmt).kind == "ExpressionStatement"
                        && s.node(block).kind == "Block"
                        && s.text(*next) == "break"
                        && same.next()?.0.node == target
                        && same.next().is_none(),
                )
            };
            if name != "unordered_remove" || terminal() != Some(true) {
                return Some(false);
            }
        }
        Some(match (name, rest) {
            ("clear", []) => true,
            ("append", [_,_,..]) if !s.node(at.node).spans.contains_key("ellipsis") => {
                // Several inline elements, never a spread or a call that can
                // relocate storage while other arguments are being read.
                let ok=rest.iter().all(|&v|self.assertion_operand(child(v),depth+1));
                if ok && self.deferred.contains(s.text(owner.node)) {
                    self.coverage.reclaimed.observe(at, true);
                }
                ok
            }
            ("append" | "unordered_remove", [v]) => {
                // A spread from fixed storage cannot alias a growing
                // destination. Do not assume this of arbitrary slice views.
                let ok = if name=="append" && s.node(at.node).spans.contains_key("ellipsis") {
                    s.node(*v).kind=="Slice"
                        && s.role(*v,"expr").is_some_and(|a|self.local(child(a),Local::Array))
                        && ["low","high"].iter().all(|k|s.role(*v,k).is_none_or(|a|self.shapes.literal(child(a),depth+1)))
                }else{self.expr(child(*v), depth + 1)};
                // A scoped owner or a same-block defer follows the header,
                // even when allocation first occurs on a later iteration.
                // No copies, escaping views or early resets can pass this proof.
                if ok && name == "append" && self.deferred.contains(s.text(owner.node)) {
                    self.coverage.reclaimed.observe(at, true);
                }
                ok
            }
            _ => false,
        })
    }

    pub(super) fn deleted_local(&self, stmt: Ref) -> Option<Ref> {
        let s = &self.r.sources[stmt.file];
        let call = s.role(stmt.node, "expr")?;
        let [arg] = s.group(call, "args") else {
            return None;
        };
        let owner = Ref { node: *arg, ..stmt };
        (s.node(stmt.node).kind == "ExpressionStatement"
            && s.node(call).kind == "Call"
            && s.node(*arg).kind == "Ident"
            && s.role(call, "callee")
                .is_some_and(|node| self.r.native_builtin(Ref { node, ..stmt }, "delete")))
        .then_some(owner)
    }

    pub(super) fn deleted_array(&self, stmt: Ref) -> Option<Ref> {
        self.deleted_local(stmt).filter(|owner| self.local(*owner, Local::ArrayOwner))
    }

    pub(super) fn array_cleanup(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let Some(body) = s.role(at.node, "stmt") else {
            return false;
        };
        let stmts: &[NodeId] = if s.node(body).kind == "Block" {
            &s.node(body).children
        } else {
            std::slice::from_ref(&body)
        };
        !stmts.is_empty()
            && stmts.iter().all(|n| {
                if !self.step(Ref { node: *n, ..at }, depth + 1) {
                    return false;
                }
                let Some(owner) = self.deleted_array(Ref { node: *n, ..at }) else {
                    return false;
                };
                self.r.symbol(owner).is_some_and(|id| {
                    let decl = self.r.symbols[id].reference;
                    decl.file == at.file && s.node(decl.node).parent == s.node(at.node).parent
                }) && self.deferred.insert(s.text(owner.node).to_owned())
            })
    }

    // Between delete and replacement allow only other owner resets. A branch,
    // transfer of control or end of the block cannot leave a stale header for
    // a later read or for the deferred cleanup.
    pub(super) fn array_reset(&mut self, at: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[at.file];
        if let Some(owner) = self.deleted_local(at) {
            // A single-path final release of a flat result consumes the
            // binding. No branch, back edge, surviving loan or later defer
            // may observe it as a live slice.
            if self.local(owner, Local::SliceOwner) || self.local(owner, Local::SpentStrings) {
                let name = s.text(owner.node);
                if self.pending_resets != 0 || self.deferred.contains(name)
                    || self.declaration_block(owner).is_none_or(|b| b.file != at.file || Some(b.node) != s.node(at.node).parent)
                    || self.array_in_range(owner) || !self.permits_view_invalidation(owner, at, depth + 1) {
                    return Some(false);
                }
                self.locals.insert(name.to_owned(), Local::ReleasedSlice);
                return Some(true);
            }
            if !self.local(owner, Local::ArrayOwner) { return None; }
            if !self.permits_view_invalidation(owner,at,depth+1) || self.array_in_range(owner)
                || self.r.symbol(owner).is_some_and(|id| {
                    let decl = self.r.symbols[id].reference;
                    !crate::scoped::names(&self.r.sources[decl.file], decl.node).is_empty()
                })
            {
                return Some(false);
            }
            self.locals
                .insert(s.text(owner.node).to_owned(), Local::ReleasedArray);
            self.pending_resets += 1;
            return Some(true);
        }
        if self.pending_resets == 0 {
            return None;
        }
        let ([lhs], [rhs]) = (s.group(at.node, "lhs"), s.group(at.node, "rhs")) else {
            return Some(false);
        };
        if s.node(at.node).kind != "Assignment"
            || s.node(at.node).op != "="
            || !self.local(Ref { node: *lhs, ..at }, Local::ReleasedArray)
            || self.fresh_owner(Ref { node: *rhs, ..at }, depth + 1) != Some(Local::ArrayOwner)
        {
            return Some(false);
        }
        self.locals
            .insert(s.text(*lhs).to_owned(), Local::ArrayOwner);
        self.pending_resets -= 1;
        Some(true)
    }
}
