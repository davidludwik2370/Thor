//! Reuse a completed lifetime and cleanup walk for an isolated subroutine.
//! The proof is request-local. Never assume a void signature is effect-free.
use super::*;

impl Analysis<'_, '_> {
    fn value_interface(&mut self, sig: Ref) -> bool {
        for role in ["params", "results"] {
            let Some(list) = self.role(sig, role) else {
                continue;
            };
            for node in self.r.sources[list.file].node(list.node).children.clone() {
                let field = Ref { node, ..list };
                let s = &self.r.sources[field.file];
                if s.node(node).data["variadic"] == true
                    || s.node(node).data["by_ptr"] == true
                    || !s.group(node, "attributes").is_empty()
                    || role == "params"
                        && self.role(field, "default").is_some_and(|v| {
                            !matches!(self.kind(v), "Literal" | "ImplicitSelector")
                                && !self.r.native_builtin(v, "true")
                                && !self.r.native_builtin(v, "false")
                        })
                {
                    return false;
                }
                let Some(ty) = self
                    .role(field, "type")
                    .or_else(|| self.role(field, "default"))
                else {
                    return false;
                };
                let t = self.r.type_of(ty);
                if self.inline_type(&t, 0) {
                    continue;
                }
                if role == "params"
                    && matches!(base(&t), Type::Pointer(_))
                    && self.role(ty, "elem").is_some_and(|e| {
                        self.r.library_member(e, "core:testing").as_deref() == Some("T")
                    })
                {
                    let [name] = s.group(node, "names") else {
                        return false;
                    };
                    let Some(body) = s.node(sig.node).parent.and_then(|n| s.role(n, "body")) else {
                        return false;
                    };
                    let mut count = 0;
                    if !s.descendants(body).all(|n| {
                        count += 1;
                        count <= MAX_STEPS
                            && (s.node(n).kind != "Ident"
                                || s.text(n) != s.text(*name)
                                || s.node(n).parent.is_some_and(|p| {
                                    s.node(p).kind == "Call"
                                        && s.group(p, "args").first() == Some(&n)
                                        && s.role(p, "callee").is_some_and(|c| {
                                            matches!(
                                                self.r
                                                    .library_member(
                                                        Ref { node: c, ..sig },
                                                        "core:testing"
                                                    )
                                                    .as_deref(),
                                                Some("expectf" | "expect")
                                            )
                                        })
                                }))
                    }) {
                        return false;
                    }
                    continue;
                }
                if role == "params"
                    && (matches!(base(&t),Type::String{name,..} if name=="string")
                        || matches!(base(&t), Type::Struct(def) if self.r.sources[def.file].node(def.node).op!="raw_union")
                            && self.r.record_fields(&t).iter().all(|(_, t)| {
                                matches!(base(t),Type::String{name,..} if name=="string")
                                    || self.inline_type(t, 0)
                            }))
                {
                    continue;
                }
                if role != "params"
                    || !matches!(base(&t),Type::Slice(elem) if self.inline_type(elem,0))
                {
                    return false;
                }
                // Restrict borrowed headers to a direct length, read-only
                // iteration or index. A store, escape or forwarded argument
                // needs the ordinary call path.
                let [name] = s.group(node, "names") else {
                    return false;
                };
                let Some(body) = s.node(sig.node).parent.and_then(|n| s.role(n, "body")) else {
                    return false;
                };
                let mut count = 0;
                for id in s.descendants(body) {
                    count += 1;
                    if count > MAX_STEPS {
                        return false;
                    }
                    if s.node(id).kind != "Ident"
                        || s.text(id) != s.text(*name)
                        || self.symbol(Ref { node: id, ..sig }) != Some(Ref { node: *name, ..sig })
                    {
                        continue;
                    }
                    let Some(p) = s.node(id).parent else {
                        return false;
                    };
                    match s.node(p).kind.as_str() {
                        "Call"
                            if s.role(p, "callee").is_some_and(|n| {
                                self.r.native_builtin(Ref { node: n, ..sig }, "len")
                            }) => {}
                        "Range"
                            if s.role(p, "expr") == Some(id)
                                && s.group(p, "names")
                                    .iter()
                                    .all(|n| s.node(*n).kind == "Ident") => {}
                        "Index"
                            if s.role(p, "expr") == Some(id)
                                && !s.ancestors(p).any(|a| {
                                    let n = s.node(a);
                                    (n.kind == "Unary" && n.op == "&")
                                        || (n.kind == "Assignment"
                                            && s.group(a, "lhs")
                                                .iter()
                                                .any(|x| s.node(*x).span.contains(s.node(id).span)))
                                }) => {}
                        _ => return false,
                    }
                }
            }
        }
        true
    }
    pub(super) fn untracked(v: &Value) -> bool {
        v.refs.is_empty()
            && v.procedures.is_empty()
            && v.allocator.is_none()
            && !v.nil_procedure
            && !v.caller_tail
            && v.file_status.is_none()
            && v.absent_when.is_empty()
            && v.fields.values().all(Self::untracked)
    }
    pub(super) fn closed_input(&mut self, state: &State, v: &Value, t: Ref) -> bool {
        let t = self.r.type_of(t);
        if matches!(base(&t), Type::Pointer(_)) {
            // The framework context is only read by reviewed testing calls.
            // Repeat their dead-input check even for an opaque caller value.
            return state
                .reachable([v.clone()])
                .iter()
                .all(|id| state.cells.get(id).is_some_and(|c| c.life & DEAD == 0));
        }
        if Self::untracked(v) && self.inline_type(&t, 0) {
            return true;
        }
        if matches!(base(&t), Type::Slice(_)) {
            return !v.unknown
                && !self.raw_summary_input(state, v)
                && v.fields.is_empty()
                && !v.refs.is_empty()
                && v.refs.iter().all(|p| {
                    state
                        .cells
                        .get(&p.id)
                        .is_some_and(|c| c.life == LIVE && !c.uncertain)
                        && Self::untracked(&state.read(p))
                });
        }
        // Never erase the identity of nonliteral text, including a view
        // into dynamic or already released storage.
        fn literal(a: &Analysis<'_, '_>, state: &State, v: &Value) -> bool {
            !v.unknown
                && v.procedures.is_empty()
                && v.allocator.is_none()
                && v.refs.iter().all(|p| {
                    let o = &a.objects[p.id];
                    (matches!(o.storage, Storage::Static) && a.kind(o.origin) == "Literal"
                        || matches!(o.storage, Storage::Caller))
                        && state.cells.get(&p.id).is_some_and(|c| {
                            c.life & DEAD == 0 && !c.uncertain && !c.value.has_refs()
                        })
                })
                && v.fields.values().all(|f| literal(a, state, f))
        }
        (matches!(base(&t), Type::String { .. })
            || matches!(base(&t), Type::Struct(_)) && !self.inline_type(&t, 0))
            && literal(self, state, v)
    }
    pub(super) fn closed_root(&mut self, proc: Ref, exits: &[Exit]) -> bool {
        if self.steps == 0
            || self.ambient_effect
            || !self.findings.is_empty()
            || self.exhausted_at.is_some()
            || !self.static_slots.is_empty()
            || self.foreign_title_slot.is_some()
            || !exits.iter().any(|e| e.control == Control::Return)
        {
            return false;
        }
        let Some(sig) = self.role(proc, "type") else {
            return false;
        };
        let arity = self.r.fields(sig, "results").len();
        let values = arity != 0 || !self.r.fields(sig, "params").is_empty();
        // Avoid rescanning signatures and bodies of trivial helpers.
        // A proposed recursive invariant has already checked a stricter
        // signature. It can only be published for recursive calls, never as
        // a closed procedure (its inline pointer arguments may be written).
        if self.induction.is_none() && values && (self.steps < 48 || !self.value_interface(sig)) {
            return false;
        }
        let s = &self.r.sources[proc.file];
        let Some(node) = s.node(proc.node).parent else {
            return false;
        };
        if s.node(node).kind != "Declaration"
            || !self.r.attributes(Ref { node, ..proc }).is_empty()
            || s.node(sig.node).data["diverging"] == true
        {
            return false;
        }
        // Inspect all objects, including ones that existed on only one
        // branch. String literals and compile-time constants are immutable.
        for object in &self.objects {
            if object.resource.is_some() || values && matches!(object.storage, Storage::Heap(_)) {
                return false;
            }
            if matches!(object.storage, Storage::Static)
                && !matches!(self.kind(object.origin), "Literal" | "Directive")
                && !(self.kind(object.origin) == "Compound"
                    && object.origin.file == proc.file
                    && s.node(proc.node)
                        .span
                        .contains(s.node(object.origin.node).span)
                    && self
                        .group(object.origin, "elems")
                        .iter()
                        .all(|n| self.kind(*n) == "Literal"))
                && !self.r.symbol(object.origin).is_some_and(|i| {
                    let sym = &self.r.symbols[i];
                    sym.constant && !sym.immutable
                })
            {
                return false;
            }
        }
        // A terminating path never resumes the caller. It may still have
        // pending defers, just as in finish() and invoke_procedure().
        exits
            .iter()
            .filter(|e| e.control != Control::Stop)
            .all(|e| {
                e.values.len() == arity
                    && e.values.iter().all(Self::untracked)
                    && e.state.exports.iter().all(|id| {
                        values
                            && matches!(self.objects[*id].storage, Storage::Caller)
                            && e.state
                                .cells
                                .get(id)
                                .is_some_and(|c| c.life == LIVE && match self.induction {
                                    Some(_) => self.induction_export(*id, c, proc),
                                    None => !c.uncertain,
                                })
                    })
                    && e.state.workers.is_empty()
                    && e.state.pools.is_empty()
                    && e.state.cleanups.is_empty()
            })
    }
    pub(super) fn can_reuse_closed(&self, state: &State, proc: Ref) -> bool {
        self.summaries.closed.contains(&proc)
            && (self.summaries.isolated.contains(&proc)
                || (!self.async_callback
                    && state.workers.is_empty()
                    && state.pools.is_empty()
                    && state.allocator == Allocator::Unknown
                    && state.temp_allocator == Allocator::Temporary(0)))
    }

    // A void root that only forwards its parameters to an already examined
    // root has no caller-owned state after the call. A literal discriminator
    // can use the callee's unconstrained parameter proof only if every use
    // is a comparison. In particular, don't erase a string passed to delete,
    // converted to cstring, or retained by another call.
    pub(super) fn forwarded_root(&mut self, proc: Ref, complete: &HashSet<Ref>) -> Option<Ref> {
        let s = &self.r.sources[proc.file];
        let body = self.role(proc, "body")?;
        let [stmt] = s.node(body.node).children.as_slice() else {
            return None;
        };
        if s.node(*stmt).kind != "ExpressionStatement" {
            return None;
        }
        let call = Ref {
            node: s.role(*stmt, "expr")?,
            ..proc
        };
        if self.kind(call) != "Call" {
            return None;
        }
        let args = self.group(call, "args");
        let [arg, label] = args.as_slice() else {
            return None;
        };
        if self.kind(*arg) != "Ident"
            || !matches!(self.kind(*label), "Literal" | "ImplicitSelector")
        {
            return None;
        }
        let sig = self.role(proc, "type")?;
        let [param] = s.node(s.role(sig.node, "params")?).children.as_slice() else {
            return None;
        };
        if s.group(*param, "names").len() != 1
            || self.symbol(*arg)?
                != (Ref {
                    node: s.group(*param, "names")[0],
                    ..proc
                })
            || s.role(sig.node, "results").is_some()
            || s.role(*param, "default").is_some()
            || !s.group(*param, "attributes").is_empty()
        {
            return None;
        }
        let callee = self.role(call, "callee")?;
        if self.kind(callee) != "Ident" || !crate::parallelcompile::known_callback(self.r, callee) {
            return None;
        }
        let plans = self.r.call_plans(call, &Substitutions::new());
        let [plan] = plans.as_slice() else {
            return None;
        };
        let target = plan.procedure;
        if !plan.bindings.is_empty() || !complete.contains(&target) {
            return None;
        }
        let other = self.role(target, "type")?;
        let t = &self.r.sources[target.file];
        let [first, second] = t.node(t.role(other.node, "params")?).children.as_slice() else {
            return None;
        };
        if t.role(other.node, "results").is_some()
            || [first, second].into_iter().any(|&n| {
                t.group(n, "names").len() != 1
                    || t.node(n).data["variadic"] == true
                    || !t.group(n, "attributes").is_empty()
                    || t.role(n, "default").is_some()
            })
        {
            return None;
        }
        if self.r.type_of(Ref {
            node: s.role(*param, "type")?,
            ..proc
        }) != self.r.type_of(Ref {
            node: t.role(*first, "type")?,
            ..target
        }) {
            return None;
        }
        let typ = self.r.type_of(Ref {
            node: t.role(*second, "type")?,
            ..target
        });
        if !(matches!(base(&typ),Type::String{name,..} if name=="string")
            && s.node(label.node).op == "string"
            || matches!(base(&typ), Type::Enum(_)) && self.kind(*label) == "ImplicitSelector")
        {
            return None;
        }
        let symbol = Ref {
            node: t.group(*second, "names")[0],
            ..target
        };
        let valid = if let Some(&ok) = self.summaries.comparison_labels.get(&symbol) {
            ok
        } else {
            let mut count = 0;
            let ok = t.descendants(t.role(target.node, "body")?).all(|node| {
                count += 1;
                count <= MAX_STEPS
                    && (t.node(node).kind != "Ident"
                        || t.text(node) != t.text(symbol.node)
                        || self.symbol(Ref { node, ..target }) != Some(symbol)
                        || t.node(node).parent.is_some_and(|p| {
                            t.node(p).kind == "Selector" && t.role(p, "field") == Some(node)
                                || t.node(p).kind == "Binary"
                                    && matches!(t.node(p).op.as_str(), "==" | "!=")
                                || t.node(p).kind == "Call"
                                    && t.role(p, "callee").is_some_and(|c| {
                                        matches!(
                                            crate::evaluation::library_member(
                                                self.r,
                                                Ref { node: c, ..target },
                                                "core:testing"
                                            )
                                            .as_deref(),
                                            Some("expectf" | "expect")
                                        ) && t.group(p, "args").iter().skip(3).any(|n| *n == node)
                                    })
                        }))
            });
            self.summaries.comparison_labels.insert(symbol, ok);
            ok
        };
        valid.then_some(target)
    }
}
