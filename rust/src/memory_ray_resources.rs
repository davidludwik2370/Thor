//! Fallible native resource constructors. A handle is opaque until a validity
//! check on that exact local succeeds. No ordinary copy, pointer or returned
//! aggregate inherits the authority to use or free a native handle.
use super::*;

impl Check<'_, '_> {
    pub(super) fn color_texture(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Selector"
            && s.role(at.node, "field")
                .is_some_and(|f| s.text(f) == "texture")
            && s.role(at.node, "expr").is_some_and(|v| {
                self.local(Ref { node: v, ..at }, Local::LiveTarget)
                    || self.local(Ref { node: v, ..at }, Local::BorrowedTarget)
            })
    }

    fn image_field(&self, at: Ref, field: &str) -> Option<usize> {
        let s = &self.r.sources[at.file];
        let obj = Ref {
            node: s.role(at.node, "expr")?,
            ..at
        };
        (s.node(at.node).kind == "Selector"
            && s.text(s.role(at.node, "field")?) == field
            && self.local(obj, Local::BorrowedImage))
        .then(|| self.r.symbol(obj))
        .flatten()
    }
    // Under the checked render-target contract the CPU readback owns exactly
    // width * height packed RGBA8 pixels. Only a call-scoped image borrow may
    // create this view; its header cannot be unloaded or reassigned in the callee.
    pub(super) fn image_pixels(&mut self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        let [ptr, len] = s.group(at.node, "args") else {
            return false;
        };
        if s.node(at.node).kind != "Call"
            || !s.role(at.node, "callee").is_some_and(|c| {
                s.text(c).ends_with("slice_ptr")
                    && self.r.library_member(r(c), "core:mem").as_deref() == Some("slice_ptr")
            })
        {
            return false;
        }
        let (Some(ty), Some(base)) = (s.role(*ptr, "type"), s.role(*ptr, "expr")) else {
            return false;
        };
        if s.node(*ptr).kind != "Cast"
            || s.node(*ptr).op != "cast"
            || s.node(ty).kind != "PointerType"
            || !s.role(ty, "elem").is_some_and(|c| {
                self.r.library_member(r(c), "vendor:raylib").as_deref() == Some("Color")
            })
        {
            return false;
        }
        let Some(id) = self.image_field(r(base), "data") else {
            return false;
        };
        let dim = |n, f| {
            let Some(n) = n else { return false };
            s.node(n).kind == "Call"
                && s.role(n, "callee")
                    .is_some_and(|c| self.r.native_builtin(r(c), "int"))
                && matches!(s.group(n,"args"),[v] if self.image_field(r(*v),f)==Some(id))
        };
        let verified = s.node(*len).kind == "Binary"
            && s.node(*len).op == "*"
            && [("width", "height"), ("height", "width")]
                .into_iter()
                .any(|(l, r)| dim(s.role(*len, "left"), l) && dim(s.role(*len, "right"), r));
        if verified {
            self.coverage.checked(Ref { node: *ptr, ..at });
            self.coverage.checked(at);
        }
        verified
    }
    pub(super) fn pixel_index(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Index"
            && s.role(at.node, "expr")
                .is_some_and(|node| self.local(Ref { node, ..at }, Local::PixelView))
            && s.role(at.node, "index")
                .is_some_and(|node| self.expr(Ref { node, ..at }, depth + 1))
    }
    pub(super) fn ray_dimension(&self, at: Ref) -> bool {
        if ["width", "height"]
            .iter()
            .any(|f| self.image_field(at, f).is_some())
        {
            return true;
        }

        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Selector"
            && s.role(at.node, "field")
                .is_some_and(|f| matches!(s.text(f), "width" | "height"))
            && s.role(at.node, "expr")
                .is_some_and(|v| self.color_texture(Ref { node: v, ..at }))
    }

    pub(super) fn ray_resource(&mut self, value: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[value.file];
        if self.window != Window::Ready || s.node(value.node).kind != "Call" {
            return None;
        }
        let callee = Ref {
            node: s.role(value.node, "callee")?,
            ..value
        };
        let args = s.group(value.node, "args");
        match (s.text(callee.node).rsplit('.').next()?, args) {
            ("LoadRenderTexture", [w, h])
                if self.ray_member(callee).as_deref() == Some("LoadRenderTexture")
                    && [w, h]
                        .iter()
                        .all(|&&n| self.resource_size(Ref { node: n, ..value }, depth + 1)) =>
            {
                Some(Local::PendingTarget)
            }
            ("LoadImageFromTexture", [v])
                if self.ray_member(callee).as_deref() == Some("LoadImageFromTexture")
                    && self.color_texture(Ref { node: *v, ..value }) =>
            {
                Some(Local::PendingImage)
            }
            _ => None,
        }
    }

    fn resource_size(&mut self, at: Ref, depth: usize) -> bool {
        if self.guarded_size(at, depth + 1) {
            return true;
        }
        if self.positive_size(at, depth + 1) {
            return true;
        }
        let s = &self.r.sources[at.file];
        // Clamp an already checked numeric expression. Cap GPU readback byte
        // counts as well as width/height; four channels still fit in an int.
        s.node(at.node).kind == "Call"
            && s.role(at.node, "callee")
                .is_some_and(|n| self.r.native_builtin(Ref { node: n, ..at }, "clamp"))
            && matches!(s.group(at.node,"args"),[v,lo,hi] if self.shapes.untyped_integer(Ref{node:*lo,..at},depth+1).zip(self.shapes.untyped_integer(Ref{node:*hi,..at},depth+1))
                .is_some_and(|(lo,hi)|1<=lo && lo<=hi && hi<=16384) && self.expr(Ref{node:*v,..at},depth+1))
    }

    fn guarded_size(&mut self, at: Ref, mut depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Ident" {
            return false;
        }
        let Some(id) = self.r.symbol(at) else {
            return false;
        };
        if !self.r.symbols[id].immutable || !self.local(at, Local::Scalar) {
            return false;
        }
        let mut lower = false;
        let mut upper = false;
        let mut previous = at.node;
        for parent in s.ancestors(at.node) {
            depth += 1;
            if !self.step(Ref { node: parent, ..at }, depth) {
                return false;
            }
            if s.node(parent).kind == "Procedure" {
                break;
            }
            if s.node(parent).kind == "If" && s.role(parent, "body") == Some(previous) {
                let Some(cond) = s.role(parent, "cond") else {
                    return false;
                };
                let mut pending = vec![(cond, depth)];
                while let Some((n, d)) = pending.pop() {
                    if !self.step(Ref { node: n, ..at }, d) {
                        return false;
                    }
                    let (Some(l), Some(r)) = (s.role(n, "left"), s.role(n, "right")) else {
                        continue;
                    };
                    if s.node(n).kind != "Binary" {
                        continue;
                    }
                    if s.node(n).op == "&&" {
                        pending.push((l, d + 1));
                        pending.push((r, d + 1));
                        continue;
                    }
                    let ident = |v| {
                        s.node(v).kind == "Ident"
                            && self.r.symbol(Ref { node: v, ..at }) == Some(id)
                    };
                    let (op, bound) = if ident(l) {
                        (s.node(n).op.as_str(), r)
                    } else if ident(r) {
                        (
                            match s.node(n).op.as_str() {
                                ">" => "<",
                                ">=" => "<=",
                                "<" => ">",
                                "<=" => ">=",
                                _ => continue,
                            },
                            l,
                        )
                    } else {
                        continue;
                    };
                    if let Some(k) = self
                        .shapes
                        .untyped_integer(Ref { node: bound, ..at }, d + 1)
                    {
                        lower |= op == ">" && k >= 0 || op == ">=" && k >= 1;
                        upper |= op == "<" && k <= 16385 || op == "<=" && k <= 16384;
                    }
                }
                if lower && upper {
                    return true;
                }
            }
            previous = parent;
        }
        false
    }
    fn validity(&self, at: Ref) -> Option<(Ref, Local, Local, bool)> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "If"
            || s.role(at.node, "init").is_some()
            || s.role(at.node, "label").is_some()
        {
            return None;
        }
        let mut call = s.role(at.node, "cond")?;
        let neg = s.node(call).kind == "Unary" && s.node(call).op == "!";
        if neg {
            call = s.role(call, "expr")?
        }
        if s.node(call).kind != "Call" {
            return None;
        }
        let [v] = s.group(call, "args") else {
            return None;
        };
        let v = Ref { node: *v, ..at };
        let c = Ref {
            node: s.role(call, "callee")?,
            ..at
        };
        let (before, after) = match self.ray_member(c)?.as_str() {
            "IsImageValid" => (Local::PendingImage, Local::LiveImage),
            "IsRenderTextureValid" => (Local::PendingTarget, Local::LiveTarget),
            _ => return None,
        };
        Some((v, before, after, neg))
    }

    pub(super) fn ray_guard_block(&self, arg: Ref, block: Option<NodeId>) -> bool {
        let s = &self.r.sources[arg.file];
        let Some(b) = block else { return false };
        let Some(p) = s.node(b).parent else {
            return false;
        };
        // No releasing a borrowed handle on some loop or helper path. Only
        // this freshly loaded local in its own validity arm can be dropped.
        self.declaration_block(arg)
            .is_some_and(|decl| decl.file == arg.file && Some(decl.node) == s.node(p).parent)
            && s.role(p, "body") == Some(b)
            && self
                .validity(Ref { node: p, ..arg })
                .is_some_and(|(v, _, _, neg)| !neg && self.r.symbol(v) == self.r.symbol(arg))
    }

    pub(super) fn resource_guard(&mut self, at: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let (v, before, live, neg) = self.validity(at)?;
        if !self.local(v, before)
            || self
                .declaration_block(v)
                .is_none_or(|b| b.file != at.file || Some(b.node) != s.node(at.node).parent)
        {
            return Some(false);
        }
        let body = Ref {
            node: s.role(at.node, "body")?,
            ..at
        };
        if self.window != Window::Ready || s.node(body.node).kind != "Block" {
            return Some(false);
        }
        let guard = s.role(at.node, "cond")?;
        let call = if neg { s.role(guard, "expr")? } else { guard };
        let partial_release = |stmt: NodeId| {
            let Some(call) = s.role(stmt, "expr") else {
                return false;
            };
            before == Local::PendingTarget
                && s.node(stmt).kind == "ExpressionStatement"
                && s.node(call).kind == "Call"
                && s.role(call, "callee").is_some_and(|node| {
                    self.ray_member(Ref { node, ..at }).as_deref() == Some("UnloadRenderTexture")
                })
                && matches!(s.group(call,"args"),[arg] if s.node(*arg).kind=="Ident" && self.r.symbol(Ref{node:*arg,..at})==self.r.symbol(v))
        };
        if let Some(alt) = s.role(at.node, "else") {
            if neg
                || s.node(alt).kind != "Block"
                || !matches!(s.node(alt).children.as_ref(),[release] if partial_release(*release))
            {
                return Some(false);
            }
        }
        let name = s.text(v.node).to_owned();
        if neg {
            // No skipped effects on failure. An entry procedure can close
            // its ready window before returning; no other operations elided.
            let mut stmts = s
                .node(body.node)
                .children
                .iter()
                .copied()
                .filter(|n| !comment_group(s, *n));
            let mut first = stmts.next()?;
            let partial=partial_release(first);
            if partial {
                first = stmts.next()?
            }
            let ret = if let Some(ret) = stmts.next() {
                if self.in_helper
                    || self.fps_on_exit
                    || self.window != Window::Ready
                    || !s.role(first, "expr").is_some_and(|e| {
                        s.node(first).kind == "ExpressionStatement"
                            && s.node(e).kind == "Call"
                            && s.group(e, "args").is_empty()
                            && s.role(e, "callee").is_some_and(|c| {
                                self.ray_member(Ref { node: c, ..at }).as_deref()
                                    == Some("CloseWindow")
                            })
                    })
                {
                    return Some(false);
                }
                ret
            } else {
                if !self.in_helper {
                    return Some(false);
                }
                first
            };
            if stmts.next().is_some()
                || s.node(ret).kind != "Return"
                || !s.group(ret, "values").is_empty()
            {
                return Some(false);
            }
            if self.cleanup.is_some(){
                // A live target surviving its guard needs an unconditional
                // unload in the same block, with no early return en route.
                let scope=s.node(at.node).parent?;
                let mut released=false;
                for &n in s.node(scope).children.iter().skip_while(|&&n|n!=at.node).skip(1){
                    if partial_release(n){released=true;break;}
                    if s.descendants(n).chain([n]).any(|i|matches!(s.node(i).kind.as_str(),"Return"|"OrReturn"|"Branch")){break;}
                }
                self.cleanup_resource(v,partial && released);
            }
            self.coverage.checked(Ref { node: call, ..at });
            self.locals.insert(name, live);
            return Some(true);
        }
        self.locals.insert(name.clone(), live);
        // Every operation that escapes the branch must preserve the entry
        // window phase. Do not reuse facts derived only on the success path.
        let ok = self.isolate_flags(|c| c.scoped_stmt(body, depth + 1));
        if ok && self.cleanup.is_some(){
            let complete=self.local(v,Local::ReleasedRay)
                && (before==Local::PendingImage || s.role(at.node,"else").is_some())
                && !s.descendants(body.node).any(|n| matches!(s.node(n).kind.as_str(),"Return"|"OrReturn"|"Branch"));
            self.cleanup_resource(v,complete);
        }
        // A failed check and a successful release both leave the local unusable.
        self.locals.insert(name, Local::ReleasedRay);
        if ok {
            self.coverage.checked(Ref { node: call, ..at });
        }
        Some(ok)
    }
}
