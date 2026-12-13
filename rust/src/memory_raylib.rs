//! Contracts for a single checked Raylib window. A title can be retained by
//! InitWindow. DrawText and MeasureText borrow their input synchronously.
use super::*;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Window {
    Cold,
    Pending,
    Ready,
    Drawing,
    Texture,
    Closed,
}

pub(super) fn buffer_address(r: &Resolver<'_>, at: Ref) -> Option<NodeId> {
    let s = &r.sources[at.file];
    if s.node(at.node).kind != "Call" {
        return None;
    }
    let [ptr] = s.group(at.node, "args") else { return None };
    if s.node(*ptr).kind != "Unary" || s.node(*ptr).op != "&" {
        return None;
    }
    let index = s.role(*ptr, "expr")?;
    if s.node(index).kind != "Index"
        || s.text(s.role(index, "index")?) != "0"
        || !r.native_builtin(
            Ref {
                node: s.role(at.node, "callee")?,
                ..at
            },
            "cstring",
        )
    {
        return None;
    }
    s.role(index, "expr")
}

impl Check<'_, '_> {
    pub(super) fn ray_member(&self, at: Ref) -> Option<String> {
        self.r.library_member(at, "vendor:raylib").or_else(|| {
            let s = &self.r.sources[at.file];
            if !matches!(
                s.text(at.node),
                "InitWindow"
                    | "CloseWindow"
                    | "IsWindowReady"
                    | "WindowShouldClose"
                    | "SetTargetFPS"
                    | "SetWindowTitle"
                    | "BeginDrawing"
                    | "EndDrawing"
                    | "GetKeyPressed"
                    | "GetMouseX"
                    | "GetMouseY"
                    | "GetMousePosition"
                    | "IsMouseButtonDown"
                    | "IsMouseButtonPressed"
                    | "IsKeyPressed"
                    | "IsKeyDown"
                    | "LoadRenderTexture" | "UnloadRenderTexture" | "IsRenderTextureValid"
                    | "BeginTextureMode" | "EndTextureMode" | "DrawTextureRec"
                    | "LoadImageFromTexture" | "IsImageValid" | "UnloadImage" | "ExportImage" | "ImageFlipVertical"
                    | "MouseButton"
                    | "GetScreenWidth" | "GetScreenHeight" | "DrawCircleV" | "DrawTriangle"
                    | "DrawRectangleRec" | "CheckCollisionPointRec"
                    | "DrawPoly"
                    | "DrawLine"
                    | "DrawLineEx"
                    | "DrawCircle"
                    | "DrawRectangle"
                    | "SetConfigFlags"
                    | "ClearBackground"
                    | "BLACK"
                    | "WHITE"
                    | "DARKGREEN"
                    | "SetTraceLogLevel"
                    | "GetRandomValue"
                    | "GetFrameTime"
                    | "DrawText"
                    | "MeasureText"
                    | "DrawRectangleLinesEx"
                    | "DrawCircleLines"
            ) && !values::ray_color(s.text(at.node))
                || !self.using_ray
                || s.node(at.node).kind != "Ident"
                || self.locals.contains_key(s.text(at.node))
                || s.selections
                    .iter()
                    .any(|import| import.wildcard || import.names.iter().any(|name| name == s.text(at.node)))
            {
                return None;
            }
            if let Some(i) = self.r.symbol(at) {
                let sym = &self.r.symbols[i];
                if self.r.sources[sym.reference.file].path.parent()
                    != Some(s.collection_roots.get("vendor")?.join("raylib").as_path())
                {
                    return None;
                }
            }
            Some(s.text(at.node).into())
        })
    }

    fn static_literal(&mut self, at: Ref, depth: usize) -> Option<Ref> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "Literal" {
            return Some(at);
        }
        self.static_literal(values::constant(self.r, at)?, depth + 1)
    }

    pub(super) fn static_text(&mut self, at: Ref, depth: usize) -> bool {
        self.static_literal(at, depth).is_some_and(|v| {
            let s = &self.r.sources[v.file];
            // Avoid encoded arbitrary bytes in native UTF-8 text routines.
            let spelling = s.text(v.node);
            s.node(v.node).op == "string"
                && spelling.len() <= 4096
                && spelling.split('\\').skip(1).all(|escape| escape.starts_with('n'))
        })
    }

    pub(super) fn borrowed_cstring(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Index"
            && s.role(at.node, "expr")
                .is_some_and(|v| self.local(Ref { node: v, ..at }, Local::CStringTable))
            && s.role(at.node, "index")
                .is_some_and(|v| self.expr(Ref { node: v, ..at }, depth + 1))
            || self.local(at, Local::BorrowedCstring)
            || self.label_address(at)
            || self.static_text(at, depth)
            || self.formatted_cstring(at, depth)
    }

    // Odin's TextFormat uses fmt.bprintf on a static buffer with one byte
    // reserved for NUL. Admit a single numeric conversion and ASCII literals
    // so truncation cannot split a multibyte character in native text drawing.
    pub(super) fn formatted_cstring(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Call"
            || !s
                .role(at.node, "callee")
                .is_some_and(|node| self.ray_member(Ref { node, ..at }).as_deref() == Some("TextFormat"))
        {
            return false;
        }
        let [fmt, arg] = s.group(at.node, "args") else {
            return false;
        };
        let fmt_ref = Ref { node: *fmt, ..at };
        let Some(lit) = self.static_literal(fmt_ref, depth + 1) else {
            return false;
        };
        let source = &self.r.sources[lit.file];
        let format = source.text(lit.node);
        let value = Ref { node: *arg, ..at };
        let numeric = match s.node(*arg).kind.as_str() {
            "Literal" => matches!(s.node(*arg).op.as_str(), "integer" | "float"),
            "Selector" => s
                .role(*arg, "expr")
                .and_then(|base| self.r.symbol(Ref { node: base, ..at }))
                .and_then(|id| {
                    let owner = &self.r.symbols[id];
                    values::constant(
                        self.r,
                        Ref {
                            node: owner.annotation?,
                            ..owner.reference
                        },
                    )
                })
                .is_some_and(|ty| {
                    let source = &self.r.sources[ty.file];
                    let field = s.role(*arg, "field").map(|n| s.text(n));
                    source.node(ty.node).kind == "StructType"
                        && source.role(ty.node, "fields").is_some_and(|fields| {
                            source.node(fields).children.iter().any(|f| {
                                self.step(Ref { node: *f, ..ty }, depth + 1)
                                    && source.group(*f, "names").iter().any(|n| Some(source.text(*n)) == field)
                                    && source
                                        .role(*f, "type")
                                        .is_some_and(|n| values::number(self.r, Ref { node: n, ..ty }))
                            })
                        })
                }),
            "Ident" => self.r.symbol(value).is_some_and(|id| {
                let sym = &self.r.symbols[id];
                sym.annotation
                    .is_some_and(|node| values::number(self.r, Ref { node, ..sym.reference }))
            }),
            "Call" => s.role(*arg, "callee").is_some_and(|node| {
                let callee = Ref { node, ..at };
                values::number(self.r, callee)
                    || self.clock_or_rand
                        && matches!(
                            self.shapes.clock_or_rand(callee, depth + 1),
                            Some(values::ClockOrRand::Milliseconds | values::ClockOrRand::Int63Max)
                        )
            }),
            _ => false,
        };
        numeric
            && source.node(lit.node).op == "string"
            && format.len() <= 4096
            && format.is_ascii()
            && !format.contains('\\')
            && format.split_once('%').is_some_and(|(_, conv)| {
                ["d", "f", ".0f"]
                    .iter()
                    .any(|verb| conv.strip_prefix(verb).is_some_and(|tail| !tail.contains('%')))
            })
            && self.expr(Ref { node: *arg, ..at }, depth + 1)
    }

    // Odin emits constant string sums in static storage. Thor also lowers
    // literal repetition in constant declarations to a native constant.
    pub(super) fn static_text_len(&mut self, at: Ref, depth: usize) -> Option<usize> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        let child = |key| s.role(at.node, key).map(|node| Ref { node, ..at });
        let n = s.node(at.node);
        let size = match n.kind.as_str() {
            "Literal" if n.op == "string" => {
                let text = s.text(at.node).strip_prefix('"')?.strip_suffix('"')?;
                if !text.is_ascii() || text.contains(['\\', '\0']) {
                    return None;
                }
                text.len()
            }
            "Ident" => return self.static_text_len(values::constant(self.r, at)?, depth + 1),
            "Binary" if n.op == "+" => self
                .static_text_len(child("left")?, depth + 1)?
                .checked_add(self.static_text_len(child("right")?, depth + 1)?)?,
            "Binary" if n.op == "*" && s.thor => {
                self.static_text_len(child("left")?, depth + 1)?.checked_mul(
                    usize::try_from(self.shapes.untyped_integer(child("right")?, depth + 1)?).ok()?,
                )?
            }
            _ => return None,
        };
        (size <= 4096).then_some(size)
    }

    pub(super) fn retained_title(&mut self, at: Ref, depth: usize) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        if self.static_text(at, depth + 1)
            || matches!(s.node(at.node).kind.as_str(), "Binary" | "Ident")
                && self.static_text_len(at, depth + 1).is_some()
        {
            return true;
        }
        if s.node(at.node).kind == "Ternary" {
            return s
                .role(at.node, "cond")
                .is_some_and(|n| self.expr(r(n), depth + 1))
                && ["x", "y"].iter().all(|k| {
                    s.role(at.node, k)
                        .is_some_and(|n| self.retained_title(r(n), depth + 1))
                });
        }
        buffer_address(self.r, at).is_some_and(|n| self.local(r(n), Local::TitleBuffer))
    }

    // Every result arm must satisfy the requested text lifetime. Validate all
    // switch operands separately, including selectors and match expressions.
    pub(super) fn title_text(&mut self, at: Ref, depth: usize, formatted: bool) -> bool {
        if !self.step(at, depth) {
            return false;
        }
        let s = &self.r.sources[at.file];
        let r = |node| Ref { node, ..at };
        match s.node(at.node).kind.as_str() {
            "Ternary" => {
                s.role(at.node, "cond").is_some_and(|n| self.expr(r(n), depth + 1))
                    && ["x", "y"].iter().all(|k| {
                        s.role(at.node, k)
                            .is_some_and(|n| self.title_text(r(n), depth + 1, formatted))
                    })
            }
            "SwitchExpr" => {
                let Some(cases) = s.node(at.node).data["cases"].as_array() else {
                    return false;
                };
                let mut results = HashSet::new();
                for case in cases {
                    let Some(id) = crate::ast::Span::from_wire(&case["result"]).and_then(|span| s.at(span, at.node))
                    else {
                        return false;
                    };
                    if !self.title_text(r(id), depth + 1, formatted) {
                        return false;
                    }
                    results.insert(id);
                }
                !results.is_empty()
                    && s.group(at.node, "args")
                        .iter()
                        .all(|n| results.contains(n) || self.expr(r(*n), depth + 1))
            }
            "Call" if formatted => {
                if !s
                    .role(at.node, "callee")
                    .is_some_and(|n| self.r.library_member(r(n), "core:fmt").as_deref() == Some("bprintf"))
                {
                    return false;
                }
                let [slice, fmt, args @ ..] = s.group(at.node, "args") else {
                    return false;
                };
                let Some(base) = s.role(*slice, "expr") else {
                    return false;
                };
                let Some(high) = s.role(*slice, "high") else {
                    return false;
                };
                if s.node(*slice).kind != "Slice"
                    || !self.local(r(base), Local::TitleBuffer)
                    || s.role(*slice, "low").is_some()
                    || s.node(high).kind != "Binary"
                    || s.node(high).op != "-"
                    || !s.role(high, "right").is_some_and(|n| s.text(n) == "1")
                    || !s.role(high, "left").is_some_and(|n| {
                        s.node(n).kind == "Call"
                            && s.role(n, "callee").is_some_and(|c| self.r.native_builtin(r(c), "len"))
                            && matches!(s.group(n,"args"),[b] if s.text(*b)==s.text(base))
                    })
                {
                    return false;
                }
                let Some(literal) = self.static_literal(r(*fmt), depth + 1) else {
                    return false;
                };
                let source = &self.r.sources[literal.file];
                let format = source.text(literal.node);
                if source.node(literal.node).op != "string"
                    || !format.is_ascii()
                    || format.len() > 4096
                    || format.contains('\\')
                {
                    return false;
                }
                let mut verbs = format.split('%').skip(1);
                for arg in args {
                    match verbs.next().and_then(|v| v.as_bytes().first()) {
                        Some(b's') if self.title_text(r(*arg), depth + 1, false) => (),
                        Some(b'd') if self.expr(r(*arg), depth + 1) => (),
                        _ => return false,
                    }
                }
                verbs.next().is_none()
            }
            _ if !formatted => {
                self.local(at, Local::AsciiText)
                    || self.static_literal(at, depth + 1).is_some_and(|v| {
                        let src = &self.r.sources[v.file];
                        src.node(v.node).op == "string"
                            && src.text(v.node).is_ascii()
                            && !src.text(v.node).contains('\\')
                    })
            }
            _ => false,
        }
    }

    pub(super) fn positive_size(&mut self, at: Ref, depth: usize) -> bool {
        if self.local(at, Local::Scalar) {
            let Some(id) = self.r.symbol(at) else {
                return false;
            };
            let sym = &self.r.symbols[id];
            let name = Ref {
                node: sym.name_node,
                ..sym.reference
            };
            if let Some(&ok) = self.sizes.get(&name) {
                return ok;
            }
            let ok = self.local_size(name, depth + 1);
            self.sizes.insert(name, ok);
            return ok;
        }
        self.constant_size(at, depth)
    }

    // The same local may be assigned on several branches. Check every write
    // and disallow taking its address before relying on its range at native calls.
    fn local_size(&mut self, name: Ref, depth: usize) -> bool {
        let s = &self.r.sources[name.file];
        let Some(sym) = self.r.symbol(name).map(|i| &self.r.symbols[i]) else {
            return false;
        };
        let decl = sym.reference;
        if sym.parameter
            || sym.result
            || sym.projection.is_some()
            || s.role(decl.node, "type").is_some()
            || s.group(decl.node, "names").len() != s.group(decl.node, "values").len()
            || !s
                .group(decl.node, "values")
                .get(sym.index)
                .is_some_and(|v| self.constant_size(Ref { node: *v, ..name }, depth + 1))
        {
            return false;
        }
        let Some(proc) = s.ancestors(decl.node).find(|n| s.node(*n).kind == "Procedure") else {
            return false;
        };
        for n in s.descendants(proc) {
            if !self.step(Ref { node: n, ..name }, depth + 1) {
                return false;
            }
            if s.node(n).kind != "Ident"
                || s.text(n) != s.text(name.node)
                || self.r.symbol(Ref { node: n, ..name }) != self.r.symbol(name)
            {
                continue;
            }
            let mut place = n;
            while let Some(p) = s.node(place).parent.filter(|p| s.node(*p).kind == "Paren") {
                if !self.step(Ref { node: p, ..name }, depth + 1) {
                    return false;
                }
                place = p;
            }
            let Some(parent) = s.node(place).parent else {
                return false;
            };
            if s.node(parent).kind == "Unary" && s.node(parent).op == "&" {
                return false;
            }
            if s.node(parent).kind == "Assignment"
                && s.group(parent, "lhs").contains(&place)
                && !(s.node(parent).op == "="
                    && s.group(parent, "lhs") == [place]
                    && matches!(s.group(parent,"rhs"),[v] if self.constant_size(Ref{node:*v,..name},depth+1)))
            {
                return false;
            }
        }
        true
    }
    fn constant_size(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "Call"
            && s.role(at.node, "callee")
                .is_some_and(|c| self.r.native_builtin(Ref { node: c, ..at }, "i32"))
        {
            return matches!(s.group(at.node,"args"),[n] if self.shapes.untyped_integer(Ref{node:*n,..at},depth+1).is_some_and(|v|(1..=4096).contains(&v)));
        }
        let value = self.shapes.untyped_integer(at, depth).or_else(|| {
            // A typed constant with a literal initializer was already supported.
            let lit = self.static_literal(at, depth)?;
            let s = &self.r.sources[lit.file];
            (s.node(lit.node).op == "integer")
                .then(|| s.text(lit.node).parse().ok())
                .flatten()
        });
        value.is_some_and(|n| (1..=4096).contains(&n))
    }

    pub(super) fn ready_guard(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "If" || s.role(at.node, "init").is_some() || s.role(at.node, "else").is_some() {
            return false;
        }
        let Some(cond) = s.role(at.node, "cond") else {
            return false;
        };
        let Some(call) = s.role(cond, "expr") else {
            return false;
        };
        if s.node(cond).kind != "Unary"
            || s.node(cond).op != "!"
            || s.node(call).kind != "Call"
            || !s.group(call, "args").is_empty()
            || !s
                .role(call, "callee")
                .is_some_and(|node| self.ray_member(Ref { node, ..at }).as_deref() == Some("IsWindowReady"))
        {
            return false;
        }
        let Some(mut body) = s.role(at.node, "body") else {
            return false;
        };
        if s.node(body).kind == "Block" {
            let mut statements = s
                .node(body)
                .children
                .iter()
                .copied()
                .filter(|node| s.node(*node).kind != "Other" || !comment_group(s, *node));
            let Some(ret) = statements.next() else { return false };
            if statements.next().is_some() {
                return false;
            }
            body = ret;
        }
        s.node(body).kind == "Return" && s.group(body, "values").is_empty()
    }

    // These deferred operations borrow only a live window and read scalar
    // storage in their own lexical scope. The guard is evaluated at exit;
    // its value at registration cannot make an invalid call safe.
    pub(super) fn deferred_fps(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        let Some(mut stmt) = s.role(at.node, "stmt") else {
            return false;
        };
        if s.node(stmt).kind == "If" {
            if s.role(stmt, "init").is_some() || s.role(stmt, "else").is_some() || s.role(stmt, "label").is_some() {
                return false;
            }
            let Some(cond) = s.role(stmt, "cond") else { return false };
            if !self.assertion_operand(child(cond), depth + 1) {
                return false;
            }
            let Some(body) = s.role(stmt, "body") else { return false };
            stmt = body;
        }
        if s.node(stmt).kind == "Block" {
            let [only] = &*s.node(stmt).children else { return false };
            stmt = *only;
        }
        if s.node(stmt).kind != "ExpressionStatement" {
            return false;
        }
        let Some(call) = s.role(stmt, "expr") else { return false };
        let Some(callee) = s.role(call, "callee") else {
            return false;
        };
        if s.node(call).kind != "Call" || self.ray_member(child(callee)).as_deref() != Some("SetTargetFPS") {
            return false;
        }
        let [fps] = s.group(call, "args") else { return false };
        if !self.fps_value(child(*fps), depth + 1) {
            self.note(
                child(call),
                "Deferred SetTargetFPS requires a live window and a fixed rate in 1..=4096 at scope exit.",
            );
            return false;
        }
        self.fps_on_exit = true;
        true
    }

    fn fps_value(&mut self, at: Ref, depth: usize) -> bool {
        matches!(self.window, Window::Ready | Window::Drawing) && self.positive_size(at, depth)
    }

    pub(super) fn ray_call(&mut self, at: Ref, callee: Ref, depth: usize, statement: bool) -> Option<bool> {
        let name = self.ray_member(callee)?;
        let s = &self.r.sources[at.file];
        let args = s.group(at.node, "args");
        let child = |node| Ref { node, ..at };
        let block = s.node(at.node).parent.and_then(|stmt| s.node(stmt).parent);
        let top = at.file == self.entry.file && block == s.role(self.entry.node, "body");
        let in_block = statement && block.is_some_and(|b| s.node(b).kind == "Block");
        let ready = matches!(self.window, Window::Ready | Window::Drawing);
        let drawing = matches!(self.window,Window::Drawing | Window::Texture);
        // A helper may own a whole frame when called between frames. It may
        // never close its caller's frame. Return and branch checks enforce
        // the entry phase on every path out of the helper.
        let owns_frame = self.active_helper.is_none_or(|(_, entry)| entry == Window::Ready);
        let ok = match (name.as_str(), args) {
            ("InitWindow", [x, y, title]) if top && in_block && self.window == Window::Cold => {
                if let Some(size) = [x, y]
                    .into_iter()
                    .find(|size| !self.positive_size(child(**size), depth + 1))
                {
                    self.note(
                        child(*size),
                        "Raylib InitWindow: vet could not establish a window dimension in the reviewed range 1..=4096.",
                    );
                    false
                } else if !self.static_text(child(*title), depth + 1) {
                    self.note(
                        child(*title),
                        "Raylib InitWindow: the window can retain this title. Vet needs a supported static string.",
                    );
                    false
                } else {
                    self.window = Window::Pending;
                    true
                }
            }
            ("CloseWindow", []) if top && in_block && self.window == Window::Ready => {
                if self.fps_on_exit {
                    self.note(
                        at,
                        "CloseWindow would close the window before a deferred SetTargetFPS runs at scope exit.",
                    );
                    return Some(false);
                }
                self.window = Window::Closed;
                true
            }
            ("BeginDrawing", []) if owns_frame && in_block && self.window == Window::Ready => {
                self.window = Window::Drawing;
                true
            }
            ("EndDrawing", []) if owns_frame && in_block && self.window == Window::Drawing => {
                self.window = Window::Ready;
                true
            }
            ("BeginTextureMode", [tex]) if owns_frame && in_block && self.window==Window::Ready && (self.local(child(*tex), Local::LiveTarget) || self.local(child(*tex),Local::BorrowedTarget)) => {
                self.window=Window::Texture; true
            }
            ("EndTextureMode", []) if owns_frame && in_block && self.window==Window::Texture => {
                self.window=Window::Ready; true
            }
            ("UnloadRenderTexture" | "UnloadImage", [v]) if in_block && self.window==Window::Ready => {
                let kind=if name=="UnloadImage" {Local::LiveImage} else {Local::LiveTarget};
                let arg=child(*v);
                if self.local(arg,kind) && (self.declaration_block(arg).is_some_and(|b|b.file==at.file && Some(b.node)==block)
                    || self.ray_guard_block(arg, block)) {
                    self.locals.insert(s.text(*v).to_owned(),Local::ReleasedRay);
                    true
                } else {false}
            }
            ("ExportImage", [img,path]) => ready && self.local(child(*img),Local::LiveImage) && self.borrowed_cstring(child(*path),depth+1),
            ("DrawTextureRec",[texture,rec,pos,tint]) => statement && self.window==Window::Drawing && self.color_texture(child(*texture))
                && [rec,pos,tint].into_iter().all(|n|self.expr(child(*n),depth+1)),
            ("DrawCircleV",[a,b,c]) => statement && drawing
                && [a,b,c].into_iter().all(|n|self.expr(child(*n),depth+1)),
            ("DrawRectangleRec",[a,b]) => statement && drawing && [a,b].into_iter().all(|n|self.expr(child(*n),depth+1)),
            ("DrawTriangle",[a,b,c,d]) => statement && drawing && [a,b,c,d].into_iter().all(|n|self.expr(child(*n),depth+1)),
            ("CheckCollisionPointRec",[a,b]) => [a,b].into_iter().all(|n|self.expr(child(*n),depth+1)),
            ("WindowShouldClose" | "GetScreenWidth" | "GetScreenHeight" | "GetKeyPressed" | "GetMouseX" | "GetMouseY" | "GetMousePosition", []) => ready,
            ("GetFrameTime", []) => ready,
            ("GetRandomValue", [lo, hi]) => {
                let mut bound = |node| {
                    self.static_literal(child(node), depth + 1).and_then(|v| {
                        let src = &self.r.sources[v.file];
                        (src.node(v.node).op == "integer")
                            .then(|| src.text(v.node).parse::<u16>().ok())
                            .flatten()
                    })
                };
                ready && bound(*lo).zip(bound(*hi)).is_some_and(|(lo, hi)| lo <= hi)
            }
            ("SetTargetFPS", [v]) => statement && self.fps_value(child(*v), depth + 1),
            ("SetConfigFlags", [v]) => {
                top && in_block
                    && self.window == Window::Cold
                    && s.node(*v).kind == "Compound"
                    && s.role(*v, "type").is_none()
                    && s.group(*v,"elems").iter().all(|flag| s.node(*flag).kind=="ImplicitSelector" && matches!(s.text(*flag),".MSAA_4X_HINT"|".WINDOW_RESIZABLE"))
            }
            ("IsKeyDown" | "IsKeyPressed" | "IsMouseButtonDown" | "IsMouseButtonPressed", [v]) => ready && (s.node(*v).kind=="ImplicitSelector"
                || name.starts_with("IsMouseButton") && s.node(*v).kind=="Selector" && s.role(*v,"expr").is_some_and(|t|
                    self.r.library_member(child(t),"vendor:raylib").as_deref()==Some("MouseButton") ||
                    self.ray_member(child(t)).as_deref()==Some("MouseButton"))),
            ("DrawLine" | "DrawRectangle", [a, b, c, d, col]) => {
                statement
                    && drawing
                    && [a, b, c, d, col].iter().all(|n| self.expr(child(**n), depth + 1))
            }
            ("DrawPoly", [center, sides, radius, rotation, color]) => statement && self.window==Window::Drawing
                && self.shapes.untyped_integer(child(*sides),depth+1).is_some_and(|n|(3..=128).contains(&n))
                && [center,radius,rotation,color].iter().all(|v|self.expr(child(**v),depth+1)),
            ("DrawRectangleLinesEx", [rec, thick, color]) => {
                statement
                    && drawing
                    && [rec, thick, color].iter().all(|n| self.expr(child(**n), depth + 1))
            }
            ("DrawLineEx" | "DrawCircle" | "DrawCircleLines", [a, b, c, col]) => {
                statement
                    && drawing
                    && [a, b, c, col].iter().all(|n| self.expr(child(**n), depth + 1))
            }
            ("SetWindowTitle", [v]) => statement && ready && self.retained_title(child(*v), depth + 1),
            ("SetTraceLogLevel", [v]) => {
                top && in_block && self.window == Window::Cold && s.node(*v).kind == "ImplicitSelector"
            }
            ("ClearBackground", [color]) => {
                statement && drawing && self.expr(child(*color), depth + 1)
            }
            ("MeasureText", [text, size]) => {
                ready && self.borrowed_cstring(child(*text), depth + 1) && self.positive_size(child(*size), depth + 1)
            }
            ("DrawText", [text, x, y, size, color]) => {
                statement
                    && self.window == Window::Drawing
                    && self.borrowed_cstring(child(*text), depth + 1)
                    && self.expr(child(*x), depth + 1)
                    && self.expr(child(*y), depth + 1)
                    && self.positive_size(child(*size), depth + 1)
                    && self.expr(child(*color), depth + 1)
            }
            _ => false,
        };
        if !ok && self.gap.is_none() {
            self.note(
                at,
                format!(
                    "Raylib {name}: the window state or arguments are outside the reviewed single-window contract."
                ),
            );
        }
        Some(ok)
    }

    pub(super) fn color(&self, at: Ref) -> bool {
        self.ray_member(at).is_some_and(|name| values::ray_color(&name))
    }
}
