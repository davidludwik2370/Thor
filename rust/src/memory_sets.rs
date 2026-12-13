//! A set value copies its header, not its backing table or the bytes of its
//! keys. Only the current owner may change that header. A clone or mathematical
//! result gets its own table but still borrows the same key bytes.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Key {
    Text,
    Borrowed(NodeId),
    Mixed,
    Number,
}

impl Key {
    // A compact join. Keeping one owner permits exact removal without
    // retaining a collection of all possible keys per copied header.
    fn joined(self, other: Self) -> Option<Self> {
        match (self, other) {
            (a, b) if a == b => Some(a),
            (Self::Number, _) | (_, Self::Number) => None,
            (Self::Text, k) | (k, Self::Text) => Some(k),
            _ => Some(Self::Mixed),
        }
    }
    fn empty(self) -> Self {
        if self == Self::Number {
            self
        } else {
            Self::Text
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Header {
    owner: Ref, // name in the original declaration
    version: NodeId,
    key: Key,
}

impl Check<'_, '_> {
    fn set_type(&self, at: Ref) -> Option<Key> {
        let s = &self.r.sources[at.file];
        let [v] = s.group(at.node, "args") else {
            return None;
        };
        let child = |node| Ref { node, ..at };
        match s.node(at.node).kind.as_str() {
            "SetType" if s.thor => {}
            "Call"
                if s.role(at.node, "callee").is_some_and(|c| {
                    s.text(c).rsplit('.').next() == Some("Set")
                        && crate::evaluation::library_member(self.r, child(c), "thor:sets")
                            .as_deref()
                            == Some("Set")
                }) => {}
            _ => return None,
        }
        if self.r.native_builtin(child(*v), "string") {
            Some(Key::Text)
        } else if values::number(self.r, child(*v)) {
            Some(Key::Number)
        } else {
            None
        }
    }

    fn header(&self, at: Ref) -> Option<Header> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Ident" {
            return None;
        }
        let Local::Set(h) = *self.locals.get(s.text(at.node))? else {
            return None;
        };
        Some(h)
    }
    fn owner_name(&self, h: Header) -> &str {
        self.r.sources[h.owner.file].text(h.owner.node)
    }
    fn current(&self, h: Header) -> bool {
        self.locals.get(self.owner_name(h)) == Some(&Local::Set(h))
    }
    pub(super) fn set_read(&self, at: Ref) -> bool {
        self.header(at).is_some_and(|h| self.current(h))
    }
    pub(super) fn numeric_set(&self, at: Ref) -> bool {
        self.header(at)
            .is_some_and(|h| h.key == Key::Number && self.current(h))
    }
    pub(super) fn set_element(&mut self, at: Ref, depth: usize) -> Option<Local> {
        // A set literal in a range owns its anonymous table for the duration
        // of the loop. Only accept numbers or static text here: there is no
        // named header to pin a borrowed key across the body.
        let key = if self.r.sources[at.file].node(at.node).kind == "Compound" {
            let key = self.set_value(at, depth)?;
            if !matches!(key, Key::Number | Key::Text) {
                return None;
            }
            self.uses_runtime = true;
            self.coverage.checked(at);
            key
        } else {
            let h = self.header(at)?;
            if !self.current(h) {
                return None;
            }
            h.key
        };
        Some(match key {
            Key::Number => Local::Scalar,
            _ => Local::SetKey,
        })
    }

    // Temporary strings and byte views can be read by a lookup but
    // cannot supply retained keys. The table never owns the key bytes.
    fn set_key(&mut self, at: Ref, key: Key, retain: bool, depth: usize) -> Option<Key> {
        if key == Key::Number {
            return self.assertion_operand(at, depth + 1).then_some(Key::Number);
        }
        if self.local(at, Local::OwnedText) {
            let sym = &self.r.symbols[self.r.symbol(at)?];
            return (sym.reference.file == at.file).then_some(Key::Borrowed(sym.name_node));
        }
        (self.shapes.constant_text(at, depth + 1)
            || !retain
                && (self.local(at, Local::SetKey) || self.text_comparison_arg(at, depth + 1)))
        .then_some(Key::Text)
    }

    // Early destruction is stricter than normal scope cleanup. Only allow
    // a fresh string used directly as a key, with no views or later uses.
    // Charge the uncommon explicit-release check to the same proof budget.
    fn release_key(&mut self, stmt: Ref, arg: Ref, depth: usize) -> bool {
        let s = &self.r.sources[arg.file];
        let Some(idx) = self.r.symbol(arg) else {
            return false;
        };
        let sym = &self.r.symbols[idx];
        let Some(block) = s.node(stmt.node).parent else {
            return false;
        };
        if sym.reference.file != arg.file
            || s.node(block).kind != "Block"
            || s.node(sym.reference.node).parent != Some(block)
            || !sym
                .value
                .is_some_and(|id| s.node(id).kind == "Interpolation")
            || self.deferred.contains(s.text(arg.node))
            || !crate::scoped::names(s, sym.reference.node).is_empty()
        {
            return false;
        }
        for local in self.locals.values() {
            if let Local::Set(h) = *local {
                if self.current(h) && (h.key == Key::Mixed || h.key == Key::Borrowed(sym.name_node))
                {
                    self.note(stmt,"A live set may still borrow these string bytes. Remove the key, clear or destroy each affected table, or defer string cleanup until after its last use.");
                    return false;
                }
            }
        }
        let mut seen = false;
        for id in s.descendants(block) {
            if !self.step(stmt, depth + 1) {
                return false;
            }
            let n = s.node(id);
            if id == sym.name_node
                || id == arg.node
                || n.kind != "Ident"
                || s.text(id) != s.text(arg.node)
            {
                continue;
            }
            if n.span.start >= s.node(stmt.node).span.start {
                return false;
            }
            let Some(parent) = n.parent else { return false };
            let p = s.node(parent);
            let child = |node| Ref { node, ..arg };
            match p.kind.as_str() {
                "Compound"
                    if s.role(parent, "type")
                        .and_then(|ty| self.set_type(child(ty)))
                        == Some(Key::Text) =>
                {
                    ()
                }
                "Assignment"
                    if matches!(p.op.as_str(), "+=" | "-=")
                        && s.group(parent, "rhs") == [id]
                        && matches!(s.group(parent,"lhs"),[v] if self.header(child(*v)).is_some() || self.local(child(*v),Local::RetiredSet)) =>
                {
                    ()
                }
                "Binary"
                    if matches!(p.op.as_str(), "in" | "not_in")
                        && s.role(parent, "left") == Some(id) =>
                {
                    ()
                }
                _ => return false,
            }
            seen = true;
        }
        seen
    }

    fn set_value(&mut self, at: Ref, depth: usize) -> Option<Key> {
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |node| Ref { node, ..at };
        // A non-set identifier rules out this interpretation immediately.
        if n.kind == "Ident" && self.header(at).is_none() { return None; }
        if !self.step(at, depth) {
            return None;
        }
        let key = match n.kind.as_str() {
            "Ident" => {
                let h = self.header(at)?;
                if !self.current(h) {
                    self.note(at, "A shallow set copy may still refer to an old table after mutation or deletion. Read the current owner or clone the set before changing it.");
                    return None;
                }
                h.key
            }
            "Paren" => self.set_value(child(s.role(at.node, "expr")?), depth + 1)?,
            "Compound" => {
                let mut key = self.set_type(child(s.role(at.node, "type")?))?;
                for &id in s.group(at.node, "elems") {
                    key = key.joined(self.set_key(child(id), key, true, depth + 1)?)?;
                }
                key
            }
            "Binary" if s.thor && matches!(n.op.as_str(), "|" | "&" | "-" | "~") => {
                let a = self.set_value(child(s.role(at.node, "left")?), depth + 1)?;
                let b = self.set_value(child(s.role(at.node, "right")?), depth + 1)?;
                let joined = a.joined(b)?;
                if matches!(n.op.as_str(), "|" | "~") {
                    joined
                } else {
                    a
                }
            }
            "Call" if !n.spans.contains_key("ellipsis") => {
                let c = s.role(at.node, "callee")?;
                if s.text(c).rsplit('.').next() != Some("clone")
                    || crate::evaluation::library_member(self.r, child(c), "thor:sets").as_deref()
                        != Some("clone")
                {
                    return None;
                }
                let [src] = s.group(at.node, "args") else {
                    return None;
                };
                self.set_value(child(*src), depth + 1)?
            }
            _ => return None,
        };
        self.coverage.checked(at);
        Some(key)
    }

    pub(super) fn bind_set(&mut self, decl: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[decl.file];
        let n = s.node(decl.node);
        let [name] = s.group(decl.node, "names") else {
            return None;
        };
        let child = |node| Ref { node, ..decl };
        if !(n.mutable || n.immutable) || s.node(*name).kind != "Ident" || s.text(*name) == "_" {
            return None;
        }
        let owner = child(*name);
        let fresh = |key| Header {
            key,
            owner,
            version: decl.node,
        };
        let typed = s.role(decl.node, "type");
        let h = match s.group(decl.node, "values") {
            [] => fresh(self.set_type(child(typed?))?),
            [value] => {
                // Parentheses and type annotations do not turn an alias into
                // an allocation. Preserve the source header in either form.
                let mut id = *value;
                while s.node(id).kind == "Paren" {
                    if !self.step(child(id), depth) {
                        return Some(false);
                    }
                    id = s.role(id, "expr")?;
                }
                let v = child(id);
                match s.node(id).kind.as_str() {
                    "Ident" => self.header(v)?,
                    "Compound"
                        if s.role(id, "type")
                            .is_some_and(|t| self.set_type(child(t)).is_some()) =>
                    {
                        fresh(self.set_value(v, depth + 1)?)
                    }
                    "Binary"
                        if s.thor && matches!(s.node(id).op.as_str(), "|" | "&" | "-" | "~") =>
                    {
                        fresh(self.set_value(v, depth + 1)?)
                    }
                    "Call"
                        if s.role(id, "callee")
                            .is_some_and(|c| s.text(c).rsplit('.').next() == Some("clone")) =>
                    {
                        fresh(self.set_value(v, depth + 1)?)
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        if let Some(t) = typed {
            if self.set_type(child(t)) != Some(h.key.empty()) {
                return Some(false);
            }
        }
        if !plain_local_attributes(s, decl.node)
            || !n.parent.is_some_and(|p| s.node(p).kind == "Block")
        {
            return Some(false);
        }
        let scoped = !crate::scoped::names(s, decl.node).is_empty();
        if h.owner != owner && (scoped || !self.current(h)) {
            return Some(false);
        }
        self.uses_runtime = true;
        Some(
            self.bind(s.text(*name), Local::Set(h))
                && (!scoped || self.deferred.insert(s.text(*name).to_owned())),
        )
    }

    pub(super) fn set_test(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |node| Ref { node, ..at };
        if n.kind == "Call"
            && s.role(at.node, "callee")
                .is_some_and(|v| self.r.native_builtin(child(v), "len"))
        {
            return matches!(s.group(at.node,"args"),[v] if self.set_value(child(*v),depth+1).is_some());
        }
        if n.kind != "Binary" {
            return false;
        }
        let (Some(a), Some(b)) = (s.role(at.node, "left"), s.role(at.node, "right")) else {
            return false;
        };
        match n.op.as_str() {
            "in" | "not_in" => self
                .set_value(child(b), depth + 1)
                .is_some_and(|k| self.set_key(child(a), k, false, depth + 1).is_some()),
            "==" | "!="
                if self.header(child(a)).is_some()
                    || self.header(child(b)).is_some()
                    || matches!(s.node(a).kind.as_str(), "Compound" | "Binary" | "Paren") =>
            {
                self.set_value(child(a), depth + 1).is_some_and(|k| {
                    self.set_value(child(b), depth + 1)
                        .is_some_and(|v| v.empty() == k.empty())
                })
            }
            "==" | "!=" if s.node(a).kind == "Call" && s.node(b).kind == "Call" => {
                [a, b].iter().all(|&v| {
                    s.role(v, "callee")
                        .is_some_and(|c| self.r.native_builtin(child(c), "type_of"))
                        && matches!(s.group(v,"args"),[x] if self.set_read(child(*x)))
                })
            }
            _ => false,
        }
    }

    // A defer through a copy freezes the header it will destroy. A defer
    // through the owner itself sees the owner's final header on block exit.
    fn saved_copy(&self, h: Header) -> bool {
        self.deferred
            .iter()
            .any(|name| name != self.owner_name(h) && self.locals.get(name) == Some(&Local::Set(h)))
    }

    // Writes must be in the owner's block. In particular, the body of
    // an iteration (including through an alias) cannot invalidate its view.
    fn update_header(&mut self, stmt: Ref, dst: Ref, h: Header, key: Option<Key>) -> bool {
        let s = &self.r.sources[stmt.file];
        let root = self.owner_name(h).to_owned();
        if !self.current(h)
            || self.saved_copy(h)
            || h.owner.file != stmt.file
            || s.node(h.owner.node).parent.and_then(|d| s.node(d).parent)
                != s.node(stmt.node).parent
            || if key.is_none() {
                self.deferred.contains(&root)
            } else {
                s.text(dst.node) != root
            }
        {
            return false;
        }
        self.locals.insert(
            root,
            key.map_or(Local::RetiredSet, |key| {
                Local::Set(Header {
                    version: stmt.node,
                    key,
                    ..h
                })
            }),
        );
        true
    }
    pub(super) fn set_store(
        &mut self,
        stmt: Ref,
        dst: Ref,
        src: Ref,
        depth: usize,
    ) -> Option<bool> {
        let h = self.header(dst)?;
        let s = &self.r.sources[stmt.file];
        let op = s.node(stmt.node).op.as_str();
        let next = match op {
            "+=" => self
                .set_key(src, h.key, true, depth + 1)
                .and_then(|key| h.key.joined(key)),
            "-=" if self.header(src).is_none() && s.node(src.node).kind != "Compound" => self
                .set_key(src, h.key, false, depth + 1)
                .map(|key| if key == h.key { key.empty() } else { h.key }),
            "|=" | "&=" | "-=" | "~=" => self
                .set_value(src, depth + 1)
                .and_then(|key| h.key.joined(key))
                .map(|joined| {
                    if matches!(op, "|=" | "~=") {
                        joined
                    } else {
                        h.key
                    }
                }),
            _ => None,
        };
        Some(next.is_some() && self.update_header(stmt, dst, h, next))
    }
    pub(super) fn set_action(
        &mut self,
        stmt: Ref,
        call: Ref,
        defer: bool,
        depth: usize,
    ) -> Option<bool> {
        let s = &self.r.sources[stmt.file];
        if s.node(call.node).kind != "Call" || s.node(call.node).spans.contains_key("ellipsis") {
            return None;
        }
        let [v] = s.group(call.node, "args") else {
            return None;
        };
        let dst = Ref { node: *v, ..call };
        let callee = Ref {
            node: s.role(call.node, "callee")?,
            ..call
        };
        if !defer && self.local(dst, Local::OwnedText) && self.r.native_builtin(callee, "delete") {
            return Some(self.release_key(stmt, dst, depth));
        }
        let h = self.header(dst)?;
        let delete = self.r.native_builtin(callee, "delete")
            || s.text(callee.node).ends_with("destroy")
                && crate::evaluation::library_member(self.r, callee, "thor:sets").as_deref()
                    == Some("destroy");
        if !delete && !self.r.native_builtin(callee, "clear") {
            return None;
        }
        if defer {
            return Some(
                delete
                    && self.current(h)
                    && !self.deferred.contains(self.owner_name(h))
                    && !self.saved_copy(h)
                    && s.node(h.owner.node).parent.and_then(|d| s.node(d).parent)
                        == s.node(stmt.node).parent
                    && self.deferred.insert(s.text(*v).to_owned()),
            );
        }
        Some(self.update_header(stmt, dst, h, (!delete).then_some(h.key.empty())))
    }
}
