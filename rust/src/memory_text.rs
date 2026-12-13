//! A temporary may be inspected in an assertion only when its own
//! construction is also elidable. Manual strings require explicit transfer.
use super::*;
impl Check<'_, '_> {
    pub(super) fn elidable_text(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind != "Interpolation"
            || s.node(at.node).data["manual_lifetime"] == true
            || !self.step(at, depth)
        {
            return false;
        }
        self.uses_runtime = true;
        s.group(at.node, "args")
            .iter()
            .all(|&node| self.assertion_operand(Ref { node, ..at }, depth + 1))
    }
    // Exact single-operation helpers. The source has no live alias because
    // it is a fresh manual expression at this call. The destination, if
    // present, starts empty and can receive ownership only once in its block.
    pub(super) fn manual_transfer(&mut self, site: Ref, stmt: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[site.file];
        let r = |node| Ref { node, ..site };
        let (&value, target) = s.group(site.node, "args").split_last()?;
        if target.len() > 1
            || s.node(value).kind != "Interpolation"
            || s.node(value).data["manual_lifetime"] != true
            || s.node(site.node).spans.contains_key("ellipsis")
        {
            return None;
        }
        let proc = self.called_body(site, depth + 1)?;
        let t = &self.r.sources[proc.file];
        let child = |node| Ref { node, ..proc };
        let sig = t.role(proc.node, "type")?;
        if t.role(sig, "results").is_some()
            || procedure_directive(t.text(proc.node))
            || !self.step(proc, depth)
        {
            return Some(false);
        }
        let params = &t.node(t.role(sig, "params")?).children;
        let [action] = t.node(t.role(proc.node, "body")?).children.as_ref() else {
            return Some(false);
        };
        let formal = |field, pointer| {
            let [n] = t.group(field, "names") else {
                return None;
            };
            if t.node(*n).kind != "Ident"
                || !t.group(field, "attributes").is_empty()
                || t.role(field, "default").is_some()
                || t.node(field).data["variadic"] == true
            {
                return None;
            }
            let mut ty = t.role(field, "type")?;
            if pointer {
                if t.node(ty).kind != "PointerType" {
                    return None;
                }
                ty = t.role(ty, "elem")?;
            }
            self.r
                .native_builtin(child(ty), "string")
                .then(|| t.text(*n))
        };
        let reads =
            |node, name: &str| t.node(node).kind == "Ident" && t.text(node) == name && name != "_";
        let receive = match (params.as_ref(), target) {
            ([text], []) => {
                let name = formal(*text, false)?;
                let call = t.role(*action, "expr")?;
                if t.node(*action).kind != "ExpressionStatement"
                    || t.node(call).kind != "Call"
                    || !self
                        .r
                        .native_builtin(child(t.role(call, "callee")?), "delete")
                    || !matches!(t.group(call,"args"),[arg] if reads(*arg,name))
                {
                    return Some(false);
                }
                None
            }
            ([out, text], [dst]) => {
                let (to, from) = (formal(*out, true)?, formal(*text, false)?);
                let Some(slot) = s.role(*dst, "expr").map(r) else {
                    return Some(false);
                };
                if s.node(*dst).kind != "Unary"
                    || s.node(*dst).op != "&"
                    || !self.local(slot, Local::EmptyString)
                    || self.declaration_block(slot) != s.node(stmt.node).parent.map(r)
                    || t.node(*action).kind != "Assignment"
                    || t.node(*action).op != "="
                    || !matches!(t.group(*action,"lhs"),[v] if t.node(*v).kind=="Deref"
                        && t.role(*v,"expr").is_some_and(|n|reads(n,to)))
                    || !matches!(t.group(*action,"rhs"),[v] if reads(*v,from))
                {
                    return Some(false);
                }
                Some(s.text(slot.node).to_owned())
            }
            _ => return Some(false),
        };
        if !self.interpolation_fields(r(value), depth + 1) {
            return Some(false);
        }
        if let Some(name) = receive {
            self.locals.insert(name, Local::OwnedText);
        }
        self.uses_runtime = true;
        self.coverage.checked(site);
        Some(true)
    }
}

// A fresh list of distinct owned strings has a simple straight-line
// invariant. Append can fail, so the number of appends is only an upper
// bound. Reading or releasing a missing slot traps with bounds checking.
// Once teardown begins, no new pushes, borrows or reordering are allowed.
impl Check<'_, '_> {
    pub(super) fn live_text_list(&self, at: Ref) -> bool {
        let s = &self.r.sources[at.file];
        s.node(at.node).kind == "Ident"
            && matches!(
                self.locals.get(s.text(at.node)),
                Some(Local::TextList(_, 0))
            )
    }

    pub(super) fn text_list_read(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        s.node(at.node).kind == "Index"
            && s.role(at.node, "expr")
                .is_some_and(|v| self.live_text_list(child(v)))
            && s.role(at.node, "index")
                .is_some_and(|v| self.assertion_operand(child(v), depth + 1))
    }

    pub(super) fn text_list_action(&mut self, site: Ref, stmt: Ref, depth: usize) -> Option<bool> {
        let s = &self.r.sources[site.file];
        let r = |node| Ref { node, ..site };
        let callee = r(s.role(site.node, "callee")?);
        let args = s.group(site.node, "args");
        let (&arg, rest) = args.split_first()?;
        let root = match s.node(arg).kind.as_str() {
            "Ident" => arg,
            "Unary" | "Index" => s.role(arg, "expr")?,
            _ => return None,
        };
        let &Local::TextList(written, freed) = self.locals.get(s.text(root))? else {
            return None;
        };
        if s.node(root).kind != "Ident"
            || self.declaration_block(r(root)) != s.node(stmt.node).parent.map(r)
            || s.node(site.node).spans.contains_key("ellipsis")
        {
            return Some(false);
        }
        let next = if s.node(arg).kind == "Unary"
            && s.node(arg).op == "&"
            && self.r.native_builtin(callee, "append")
        {
            if freed != 0
                || rest.is_empty()
                || !rest.iter().all(|&v| {
                    s.node(v).data["manual_lifetime"] == true
                        && self.interpolation_fields(r(v), depth + 1)
                })
            {
                return Some(false);
            }
            Local::TextList(written + rest.len(), 0)
        } else if rest.is_empty() && self.r.native_builtin(callee, "delete") {
            match s.node(arg).kind.as_str() {
                "Ident" if freed == written => Local::RetiredList,
                "Index"
                    if freed < written
                        && s.role(arg, "index").is_some_and(|i| {
                            s.node(i).kind == "Literal"
                                && s.node(i).op == "integer"
                                && s.text(i).parse::<usize>() == Ok(freed)
                        }) =>
                {
                    Local::TextList(written, freed + 1)
                }
                _ => return Some(false),
            }
        } else {
            return Some(false);
        };
        self.locals.insert(s.text(root).to_owned(), next);
        self.uses_runtime = true;
        self.coverage.checked(site);
        Some(true)
    }
}
