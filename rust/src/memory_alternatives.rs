//! A tuple can cross a helper boundary without transferring any storage when
//! each field is reference-free or a string backed by static storage. Check
//! both producers before binding a single destination, even for discards.
use super::*;

impl Check<'_, '_> {
    pub(super) fn is_tuple_default(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "OrElse"
            && s.role(at.node, "y")
                .is_some_and(|v| s.node(v).kind == "FallbackList")
    }

    pub(super) fn tuple_call(
        &mut self,
        at: Ref,
        status: bool,
        depth: usize,
    ) -> Option<(usize, u64)> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Call" || !self.step(at, depth) {
            return None;
        }
        let args = s.group(at.node, "args");
        let callee = Ref {
            node: s.role(at.node, "callee")?,
            ..at
        };
        if status
            && args.is_empty()
            && self.r.library_member(callee, "core:sys/info").as_deref() == Some("cpu_core_count")
        {
            self.coverage.checked(at);
            return Some((2, 0));
        }
        let p = self.called_body(at, depth + 1)?;
        let t = &self.r.sources[p.file];
        let fields = &t.node(t.role(t.role(p.node, "type")?, "results")?).children;
        let count = fields.len();
        if count == 0 || count > 64 || status && count < 2 {
            return None;
        }
        let mut text = 0;
        for (i, &f) in fields.iter().enumerate() {
            if t.node(f).kind != "Field"
                || t.role(f, "default").is_some()
                || !t.group(f, "attributes").is_empty()
                || t.group(f, "names").len() > 1
                || t.group(f, "names")
                    .iter()
                    .any(|n| t.names.get(t.node(*n).name) != "_")
            {
                return None;
            }
            let ty = Ref {
                node: t.role(f, "type")?,
                ..p
            };
            if status && i == count - 1 {
                if !self.r.native_builtin(ty, "bool") {
                    return None;
                }
            } else if self.r.native_builtin(ty, "string") {
                text |= 1 << i;
            } else if !self.shapes.plain(ty, depth + 1) {
                return None;
            }
        }
        if !self.check_helper(p, args, at, depth + 1, Some(Results::Tuple { count, text })) {
            return None;
        }
        self.coverage.checked(at);
        Some((count - usize::from(status), text))
    }
    fn tuple_member(&mut self, at: Ref, text: bool, depth: usize) -> bool {
        if text {
            self.static_text(at, depth + 1) || self.tuple_call(at, false, depth + 1) == Some((1, 1))
        } else {
            self.expr(at, depth + 1)
        }
    }
    fn alternatives(&mut self, at: Ref, names: &[NodeId], depth: usize) -> Option<(usize, u64)> {
        let s = &self.r.sources[at.file];
        if s.thor && s.node(at.node).kind == "OrPanic" {
            // Only the success path binds the tuple, with the bool removed.
            return self.tuple_call(Ref { node: s.role(at.node, "expr")?, ..at }, true, depth + 1);
        }
        let source = Ref {
            node: s.role(at.node, "x")?,
            ..at
        };
        let fallback=s.role(at.node,"y")?;
        if s.node(fallback).kind=="Call" && self.r.native_builtin(Ref{node:s.role(fallback,"callee")?,..at},"panic")
            && matches!(s.group(fallback,"args"),[msg] if s.node(*msg).kind=="Literal" && s.node(*msg).op=="string"){
            return self.tuple_call(source,true,depth+1);
        }
        if s.node(fallback).kind!="FallbackList"{return None;}
        let defaults = s.group(fallback, "args");
        let (count, text) = self.tuple_call(source, true, depth + 1)?;
        if count != defaults.len() {
            return None;
        }
        // The default may not run. Never import positive facts from it.
        let ok = self.isolate_flags(|c| {
            defaults.iter().enumerate().all(|(i, &node)| {
                if s.text(node) == "_" {
                    return names.get(i).is_some_and(|n| s.text(*n) == "_");
                }
                c.tuple_member(Ref { node, ..at }, text & (1 << i) != 0, depth + 1)
            })
        });
        ok.then_some((count, text))
    }
    pub(super) fn tuple_bindings(
        &mut self,
        at: Ref,
        names: &[NodeId],
        declare: bool,
        depth: usize,
    ) -> bool {
        let s = &self.r.sources[at.file];
        let Some((count, text)) = self.alternatives(at, names, depth + 1) else {
            return false;
        };
        count == names.len()
            && names.iter().enumerate().all(|(i, &node)| {
                let kind = if text & (1 << i) != 0 {
                    Local::Text
                } else {
                    Local::Scalar
                };
                s.node(node).kind == "Ident"
                    && (s.text(node) == "_"
                        || if declare {
                            self.bind(s.text(node), kind)
                        } else {
                            self.locals.get(s.text(node)) == Some(&kind)
                        })
            })
    }
    pub(super) fn tuple_values(
        &mut self,
        at: Ref,
        values: &[NodeId],
        count: usize,
        text: u64,
        depth: usize,
    ) -> bool {
        if let [node] = values {
            let v = Ref { node: *node, ..at };
            if count>1 && self.r.sources[at.file].node(*node).kind=="SwitchExpr" {
                return self.result_slots(v,count,false,depth+1).is_some_and(|slots|
                    slots.iter().enumerate().all(|(i,slot)|*slot==if text&(1<<i)!=0 {results::Slot::Text} else {results::Slot::Plain}));
            }
            if self.is_tuple_default(v) {
                return self.alternatives(v, &[], depth + 1) == Some((count, text));
            }
        }
        count == values.len()
            && values.iter().enumerate().all(|(i, &node)| {
                self.tuple_member(Ref { node, ..at }, text & (1 << i) != 0, depth + 1)
            })
    }
}

impl Check<'_, '_> {
    // A checked body proves the callee, not expressions supplied by its
    // caller. Require exact arity and independent, reference-free values.
    pub(super) fn checked_tuple(&mut self, at: Ref, count:usize, depth:usize) -> Option<()> {
        let s=&self.r.sources[at.file];
        if s.node(at.node).kind!="Call" || s.node(at.node).spans.contains_key("ellipsis"){return None;}
        let target=self.called_body(at,depth+1)?;
        let t=&self.r.sources[target.file];
        if t.node(target.node).data["pure"]!=true || !self.proofs?.checked_monomorphic(target){return None;}
        let sig=t.role(target.node,"type")?;
        let args=s.group(at.node,"args");
        for (role,want) in [("params",args.len()),("results",count)]{
            let mut fields=0;
            for &id in &t.node(t.role(sig,role)?).children {
                if !self.step(Ref{node:id,..target},depth+1) || t.node(id).kind!="Field" || t.role(id,"default").is_some()
                    || !t.group(id,"attributes").is_empty() || t.node(id).data["using_field"]==true || t.node(id).data["variadic"]==true
                    || !self.shapes.plain(Ref{node:t.role(id,"type")?,..target},depth+2){return None;}
                fields+=t.group(id,"names").len().max(1);
            }
            if fields!=want {return None;}
        }
        if !args.iter().all(|&node|self.required_expr(Ref{node,..at},depth+1)){return None;}
        self.coverage.checked(at);
        Some(())
    }
}
