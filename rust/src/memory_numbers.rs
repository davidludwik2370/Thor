//! The logical Thor number is a value with independent storage on copy.
//! The native package also exposes ordinary Odin headers. Those only get
//! independent storage from an explicit constructor, clone or component getter.
//! Neither representation can be exposed to a general pointer operation here.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Form {
    Native,
    Logical,
    Header,
}

impl Check<'_, '_> {
    fn big_member(&self, at: Ref) -> Option<String> {
        let s = &self.r.sources[at.file];
        let c = s.role(at.node, "callee")?;
        crate::evaluation::library_member(self.r, Ref { node: c, ..at }, "thor:big")
    }

    // A local type alias carries constructor rights only. It is never a value,
    // an owning header or a procedure with an inferred effect.
    fn number_type(&self, at: Ref) -> Option<bool> {
        match self.r.logical_type(at) {
            Some(crate::semantics::Type::BigInteger) => Some(false),
            Some(crate::semantics::Type::BigRational) => Some(true),
            _ => [false, true]
                .into_iter()
                .find(|k| self.local(at, Local::BigType(*k))),
        }
    }

    pub(super) fn logical_operand(&mut self, at: Ref, depth: usize) -> bool {
        self.numeric(at, depth) == Some(Form::Logical)
    }
    pub(super) fn live_number(&mut self, at: Ref, depth: usize) -> bool {
        matches!(self.numeric(at, depth), Some(Form::Logical | Form::Header))
    }
    pub(super) fn big_operand(&mut self, at: Ref, depth: usize) -> bool {
        matches!(self.numeric(at, depth), Some(Form::Logical | Form::Native))
    }
    // An arithmetic node has one or two fixed operands. Recognize a
    // literal here directly, without another walk or a cache lookup.
    fn number_child(&mut self, at: Ref, depth: usize) -> Option<Form> {
        let n = self.r.sources[at.file].node(at.node);
        if n.kind == "Literal" && depth <= values::NESTING_LIMIT {
            return matches!(n.op.as_str(), "integer" | "float").then_some(Form::Native);
        }
        self.numeric(at, depth)
    }
    fn numeric(&mut self, at: Ref, depth: usize) -> Option<Form> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |node| Ref { node, ..at };
        let part = |k| s.role(at.node, k).map(child);
        if self.shapes.folded_number(at) {
            return Some(Form::Logical);
        }
        match n.kind.as_str() {
            "Literal" if matches!(n.op.as_str(), "float" | "integer") => Some(Form::Native),
            "Ident" if self.local(at, Local::Big) || self.local(at, Local::BorrowedLogical) => {
                Some(Form::Logical)
            }
            "Ident" if self.local(at, Local::LibraryBig) || self.local(at, Local::BorrowedBig) => {
                Some(Form::Header)
            }
            "Ident" if self.local(at, Local::Scalar) => Some(Form::Native),
            "Ident"
                if values::constant(self.r, at)
                    .is_some_and(|v| self.shapes.constant_number(v, depth + 1) == Some(true)) =>
            {
                Some(Form::Logical)
            }
            "Ident" if self.local(at, Local::NumberConstant) => Some(Form::Logical),
            // The frontend wraps a receiver call with a duplicate selector.
            // No other kind of Other node is transparent.
            "Other" => {
                let [sel, call] = n.children.as_ref() else {
                    return None;
                };
                if s.node(*sel).kind != "Selector"
                    || s.node(*sel).op != "->"
                    || s.node(*call).kind != "Call"
                    || s.node(*call).span != n.span
                    || s.node(s.role(*call, "callee")?).span != s.node(*sel).span
                {
                    return None;
                }
                self.numeric(child(*call), depth + 1)
            }
            "Ternary" => {
                let cond = part("cond")?;
                if self.r.native_builtin(cond, "true") {
                    return self.number_child(part("x")?, depth + 1);
                }
                if self.r.native_builtin(cond, "false") {
                    return self.number_child(part("y")?, depth + 1);
                }
                if !self.assertion_operand(cond, depth + 1) {
                    return None;
                }
                let mut logical = false;
                for k in ["x", "y"] {
                    let v = part(k)?;
                    let mut form = None;
                    if !self.isolate_flags(|c| {
                        form = c.numeric(v, depth + 1);
                        matches!(form, Some(Form::Logical | Form::Native))
                    }) {
                        return None;
                    }
                    logical |= form == Some(Form::Logical);
                }
                logical.then_some(Form::Logical)
            }
            "OrElse" => {
                let first = part("x")?;
                if s.node(first.node).kind != "Call"
                    || s.node(first.node).spans.contains_key("ellipsis")
                {
                    return None;
                }
                self.number_type(child(s.role(first.node, "callee")?))?;
                let [text] = s.group(first.node, "args") else {
                    return None;
                };
                let fallback = part("y")?;
                if !self.static_text(child(*text), depth + 1)
                    || !self.isolate_flags(|c| c.big_operand(fallback, depth + 1))
                {
                    return None;
                }
                self.coverage.checked(first);
                Some(Form::Logical)
            }
            "SwitchExpr" if self.number_switch(at, 1, false, depth + 1) => Some(Form::Logical),
            "Paren" => self.number_child(part("expr")?, depth + 1),
            "Unary" if matches!(n.op.as_str(), "+" | "-" | "~") => {
                self.number_child(part("expr")?, depth + 1)
            }
            "Binary"
                if matches!(
                    n.op.as_str(),
                    "+" | "-"
                        | "*"
                        | "/"
                        | "%"
                        | "%%"
                        | "**"
                        | "&"
                        | "|"
                        | "~"
                        | "&~"
                        | "<<"
                        | ">>"
                ) =>
            {
                let a = self.number_child(part("left")?, depth + 1)?;
                let b = self.number_child(part("right")?, depth + 1)?;
                Some(if a == Form::Native && b == Form::Native {
                    Form::Native
                } else {
                    Form::Logical
                })
            }
            "Index" if self.number_index(at, depth + 1, false) => Some(Form::Logical),
            "Selector" => {
                let root = part("expr")?;
                let field = s.text(part("field")?.node);
                if self.number_field(at, false).is_some()
                    || self.tree_number(at, false, depth + 1)
                    || matches!(field, "numerator" | "denominator")
                        && (self.live_number(root, depth + 1)
                            || s.node(root.node).kind == "Ident"
                                && matches!(
                                self.locals.get(s.text(root.node)),
                                Some(Local::BigAddress(owner)) if self.local(*owner,Local::Big)))
                {
                    Some(Form::Logical)
                } else {
                    None
                }
            }
            "Call" => {
                let c = part("callee")?;
                let args = s.group(at.node, "args");
                if (self.r.native_builtin(c, "min") || self.r.native_builtin(c, "max"))
                    && matches!(args,[ty] if values::number(self.r,child(*ty))
                        || self.r.native_builtin(child(*ty),"u128") || self.r.native_builtin(child(*ty),"i128"))
                {
                    self.coverage.checked(at);
                    return Some(Form::Native);
                }
                if self.number_method(at, c, args, depth + 1) == Some(true) {
                    self.coverage.checked(at);
                    return Some(Form::Logical);
                }
                if !n.spans.contains_key("ellipsis")
                    && (matches!(args,[_] if self.r.native_builtin(c,"abs"))
                        || matches!(args,[_,_,_] if self.r.native_builtin(c,"clamp")))
                {
                    let mut logical = false;
                    for &id in args {
                        match self.numeric(child(id), depth + 1)? {
                            Form::Logical => logical = true,
                            Form::Native => (),
                            Form::Header => return None,
                        }
                    }
                    if logical {
                        self.coverage.checked(at);
                        return Some(Form::Logical);
                    }
                    return None;
                }
                if self.number_type(c).is_some() && self.numeric_arguments(at, args, depth + 1) {
                    self.coverage.checked(at);
                    return Some(Form::Logical);
                }
                if matches!(
                    s.text(c.node).rsplit('.').next(),
                    Some("clone" | "fraction" | "numerator" | "denominator")
                ) {
                    let ok = match self.big_member(at).as_deref() {
                        Some("clone" | "numerator" | "denominator") => {
                            matches!(args,[v] if self.live_number(child(*v),depth+1))
                        }
                        Some("fraction") => {
                            args.len() == 2 && self.numeric_arguments(at, args, depth + 1)
                        }
                        _ => false,
                    };
                    if ok {
                        self.coverage.checked(at);
                        return Some(Form::Header);
                    }
                }
                let p = self.called_body(at, depth + 1)?;
                let t = &self.r.sources[p.file];
                let sig = t.role(p.node, "type")?;
                let list = t.role(sig, "results")?;
                let [field] = t.node(list).children.as_ref() else {
                    return None;
                };
                if t.role(*field, "default").is_some()
                    || !t.group(*field, "attributes").is_empty()
                    || t.group(*field, "names")
                        .iter()
                        .any(|&n| t.names.get(t.node(n).name) != "_")
                {
                    return None;
                }
                let ty = Ref {
                    node: t.role(*field, "type")?,
                    ..p
                };
                if !t.thor {
                    // A native by-value return can be a shallow header copy.
                    // Require an actual fresh clone in the return expression.
                    let [arg] = args else {
                        return None;
                    };
                    if n.spans.contains_key("ellipsis")
                        || !self.native_number_clone(p, sig, ty, depth + 1)?
                        || !self.live_number(child(*arg), depth + 1)
                    {
                        return None;
                    }
                    self.coverage.checked(at);
                    return Some(Form::Header);
                }
                if self.r.logical_type(ty).is_none() {
                    if t.node(ty.node).kind != "Ident"
                        || !self
                            .shapes
                            .specialization(p, at)?
                            .get(t.text(ty.node))?
                            .big_name()
                            .is_some()
                    {
                        return None;
                    }
                }
                if t.node(p.node).data["pure"] == true {
                    if !self
                        .proofs
                        .is_some_and(|proof| proof.checked_monomorphic(p))
                    {
                        return None;
                    }
                    let mut supplied = args.iter();
                    for &f in t.node(t.role(sig, "params")?).children.iter() {
                        if t.role(f, "default").is_some()
                            || !t.group(f, "attributes").is_empty()
                            || t.node(f).data["variadic"] == true
                        {
                            return None;
                        }
                        let ty = Ref {
                            node: t.role(f, "type")?,
                            ..p
                        };
                        for _ in t.group(f, "names") {
                            let a = child(*supplied.next()?);
                            if !(self.r.logical_type(ty).is_some()
                                && self.live_number(a, depth + 1)
                                || values::number(self.r, ty)
                                    && self.assertion_operand(a, depth + 1))
                            {
                                return None;
                            }
                        }
                    }
                    if supplied.next().is_some() {
                        return None;
                    }
                } else if !self.component_borrow(p, at, depth + 1)
                    && !self.check_helper(p, args, at, depth + 1, Some(Results::Number))
                {
                    return None;
                }
                self.coverage.checked(at);
                Some(Form::Logical)
            }
            _ => None,
        }
    }
    fn native_number_clone(&mut self, p: Ref, sig: NodeId, ty: Ref, depth: usize) -> Option<bool> {
        if !self.step(p, depth) {
            return None;
        }
        let s = &self.r.sources[p.file];
        let child = |node| Ref { node, ..p };
        let [param] = s.node(s.role(sig, "params")?).children.as_ref() else {
            return None;
        };
        let [name] = s.group(*param, "names") else {
            return None;
        };
        let [stmt] = s.node(s.role(p.node, "body")?).children.as_ref() else {
            return None;
        };
        let [expr] = s.group(*stmt, "values") else {
            return None;
        };
        let [arg] = s.group(*expr, "args") else {
            return None;
        };
        let kind = crate::evaluation::library_member(self.r, ty, "thor:big")?;
        let input = child(s.role(*param, "type")?);
        let ok = matches!(kind.as_str(), "Integer" | "Rational")
            && crate::evaluation::library_member(self.r, input, "thor:big")? == kind
            && s.node(*param).kind == "Field"
            && s.role(*param, "default").is_none()
            && s.group(*param, "attributes").is_empty()
            && s.node(*param).data["using_field"] != true
            && s.node(*param).data["variadic"] != true
            && s.node(*name).kind == "Ident"
            && s.node(*stmt).kind == "Return"
            && s.node(*expr).kind == "Call"
            && !s.node(*expr).spans.contains_key("ellipsis")
            && self.big_member(child(*expr)).as_deref() == Some("clone")
            && s.node(*arg).kind == "Ident"
            && s.text(*arg) == s.text(*name)
            && !procedure_directive(s.text(p.node));
        if ok {
            // The only operation in the native body transfers the clone
            // directly. The caller's own cleanup is tracked separately.
            let site = child(*expr);
            self.coverage.checked(site);
            if let Some(v @ None) = self.coverage.reclaimed.get_mut(&site) {
                *v = Some(true);
            }
        }
        Some(ok)
    }

    // A pointer specialization cannot reuse a summary for a value parameter.
    // Only the logical component read copies out an independent owner. No
    // other use of this borrow (including a defer or default) is permitted.
    fn component_borrow(&mut self, p: Ref, call: Ref, depth: usize) -> bool {
        let caller = &self.r.sources[call.file];
        let [arg] = caller.group(call.node, "args") else {
            return false;
        };
        let record = self.live_record(Ref { node: *arg, ..call });
        if !(record.is_some()
            || caller.node(*arg).kind == "Unary"
                && caller.node(*arg).op == "&"
                && caller
                    .role(*arg, "expr")
                    .is_some_and(|node| self.local(Ref { node, ..call }, Local::Big)))
            || !self.step(p, depth)
        {
            return false;
        }
        let s = &self.r.sources[p.file];
        let Some(params) = s.role(p.node, "type").and_then(|sig| s.role(sig, "params")) else {
            return false;
        };
        let [f] = s.node(params).children.as_ref() else {
            return false;
        };
        let [name] = s.group(*f, "names") else {
            return false;
        };
        let Some(body) = s.role(p.node, "body") else {
            return false;
        };
        let [ret] = s.node(body).children.as_ref() else {
            return false;
        };
        let [value] = s.group(*ret, "values") else {
            return false;
        };
        !procedure_directive(s.text(p.node))
            && s.role(*f, "default").is_none()
            && s.group(*f, "attributes").is_empty()
            && s.node(*f).data["variadic"] != true
            && s.node(*ret).kind == "Return"
            && s.node(*value).kind == "Selector"
            && s.role(*value, "expr")
                .is_some_and(|v| s.node(v).kind == "Ident" && s.text(v) == s.text(*name))
            && s.role(*value, "field").is_some_and(|v| match record {
                Some(field) => s.text(v) == self.r.sources[field.file].text(field.node),
                None => matches!(s.text(v), "numerator" | "denominator"),
            })
    }

    fn numeric_arguments(&mut self, at: Ref, args: &[NodeId], depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        (1..=2).contains(&args.len())
            && args.iter().all(|&arg| {
                let v = if s.node(arg).kind == "FieldValue" {
                    if !s
                        .role(arg, "field")
                        .is_some_and(|n| matches!(s.text(n), "numerator" | "denominator"))
                    {
                        return false;
                    }
                    let Some(v) = s.role(arg, "value") else {
                        return false;
                    };
                    v
                } else {
                    arg
                };
                self.number_child(Ref { node: v, ..at }, depth + 1)
                    .is_some()
            })
    }
    pub(super) fn number_observer(&mut self, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[at.file];
        if !self.uses_runtime || s.node(at.node).kind != "Call" {
            return false;
        }
        let Some(p) = self.called_body(at, depth + 1) else {
            return false;
        };
        let t = &self.r.sources[p.file];
        let Some(sig) = t.role(p.node, "type") else {
            return false;
        };
        let args = s.group(at.node, "args");
        t.role(sig, "results").is_none()
            && args
                .iter()
                .any(|&node| self.live_number(Ref { node, ..at }, depth + 1))
            && self.check_helper(p, args, at, depth + 1, Some(Results::InspectNumber))
    }
    pub(super) fn number_predicate(&mut self, at: Ref, depth: usize) -> bool {
        // A predicate can be the very first use of a logical number.
        let s = &self.r.sources[at.file];
        let n = s.node(at.node);
        let child = |node| Ref { node, ..at };
        if n.kind == "Binary" && matches!(n.op.as_str(), "in" | "not_in") {
            return self.numeric_membership(at, depth + 1);
        }
        if n.kind == "Binary" && matches!(n.op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") {
            let (Some(a), Some(b)) = (s.role(at.node, "left"), s.role(at.node, "right")) else {
                return false;
            };
            if self.local(child(a), Local::Scalar) && s.node(b).kind == "ImplicitSelector" {
                return true;
            }
            let mut operand = |v| {
                let at = child(v);
                if depth < values::NESTING_LIMIT
                    && (self.local(at, Local::Scalar)
                        || self.immediate(at, depth + 1) && s.node(v).op != "rune")
                {
                    Some(Form::Native)
                } else if s.node(v).kind == "Literal" {
                    None
                } else {
                    self.numeric(at, depth + 1)
                }
            };
            if let Some(l) = operand(a) {
                return operand(b).is_some_and(|r| l != Form::Native || r != Form::Native);
            }
        }
        if n.kind != "Call" {
            return false;
        }
        let args = s.group(at.node, "args");
        let ok = match self.big_member(at).as_deref() {
            Some("equal") => args.len() == 2,
            Some("is_zero") => args.len() == 1,
            _ => false,
        } && args
            .iter()
            .all(|&node| self.live_number(child(node), depth + 1));
        if ok {
            self.coverage.checked(at);
        }
        ok
    }
    fn number_record_field(&self, at: Ref) -> Option<Ref> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "StructType"
            && s.role(at.node, "params").is_none()
            && !s.text(at.node).contains('#')
        {
            let [f] = s.node(s.role(at.node, "fields")?).children.as_ref() else {
                return None;
            };
            let [name] = s.group(*f, "names") else {
                return None;
            };
            if s.text(*name) != "_" && s.role(*f, "default").is_none()
                && s.group(*f, "attributes").is_empty()
                && self
                    .r
                    .logical_type(Ref {
                        node: s.role(*f, "type")?,
                        ..at
                    })
                    .is_some()
            {
                return Some(Ref { node: *name, ..at });
            }
        }
        None
    }
    fn number_record(&mut self, at: Ref, depth: usize) -> Option<Local> {
        let s = &self.r.sources[at.file];
        if s.node(at.node).kind == "StructType" {
            return self.number_record_field(at).map(Local::BigFieldType);
        }
        if s.node(at.node).kind == "Ident" {
            return match self.locals.get(s.text(at.node))? {
                Local::BigField(_, generation) => Some(Local::ShallowBig(at, *generation)),
                k @ Local::ShallowBig(..) if self.live_record(at).is_some() => Some(*k),
                _ => None,
            };
        }
        if s.node(at.node).kind == "Call" && !s.node(at.node).spans.contains_key("ellipsis") {
            let [arg] = s.group(at.node, "args") else {
                return None;
            };
            let field = self.live_record(Ref { node: *arg, ..at })?;
            let c = Ref {
                node: s.role(at.node, "callee")?,
                ..at
            };
            if crate::evaluation::library_member(self.r, c, "thor:pure").as_deref() == Some("clone")
            {
                self.coverage.checked(at);
                return Some(Local::BigField(field, at));
            }
        }
        if s.node(at.node).kind != "Compound" {
            return None;
        }
        let ty = s.role(at.node, "type")?;
        let field = match self.locals.get(s.text(ty)) {
            Some(Local::BigFieldType(field)) => *field,
            // A package declaration has no entry in the local value table.
            // Resolve its actual type definition and apply the same layout
            // restrictions, including when it lives in another file.
            None if s.node(ty).kind == "Ident" => {
                let sym = &self.r.symbols[self.r.symbol(Ref { node: ty, ..at })?];
                let decl = sym.reference;
                let src = &self.r.sources[decl.file];
                if !sym.constant || sym.projection.is_some() || src.node(sym.scope).kind != "File"
                    || src.group(decl.node, "names").len() != 1
                    || !src.group(decl.node, "attributes").is_empty()
                {
                    return None;
                }
                self.number_record_field(Ref { node: sym.value?, ..decl })?
            }
            _ => return None,
        };
        let [member] = s.group(at.node, "elems") else {
            return None;
        };
        let value = if s.node(*member).kind == "FieldValue" {
            if s.text(s.role(*member, "field")?) != self.r.sources[field.file].text(field.node) {
                return None;
            }
            s.role(*member, "value")?
        } else {
            *member
        };
        self.big_operand(Ref { node: value, ..at }, depth + 1)
            .then_some(Local::BigField(field, at))
    }
    pub(super) fn number_binding(
        &mut self,
        at: Ref,
        names: &[NodeId],
        values: &[NodeId],
        depth: usize,
    ) -> Option<bool> {
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        if let Some(node) = s.role(at.node, "type") {
            let ty = child(node);
            if let ([name], []) = (names, values) {
                if let Some(k) = self.number_container(ty) {
                    self.uses_runtime = true;
                    return Some(self.bind(s.text(*name), k));
                }
            }
            let kind = if self.r.logical_type(ty).is_some() {
                Local::Big
            } else if values.is_empty()
                && matches!(
                    s.text(node).rsplit('.').next(),
                    Some("Integer" | "Rational")
                )
                && matches!(
                    crate::evaluation::library_member(self.r, ty, "thor:big").as_deref(),
                    Some("Integer" | "Rational")
                )
            {
                Local::LibraryBig
            } else {
                return None;
            };
            self.uses_runtime = true;
            return Some(
                (values.is_empty()
                    || names.len() == values.len()
                        && values
                            .iter()
                            .all(|v| self.big_operand(child(*v), depth + 1)))
                    && names.iter().all(|n| self.bind(s.text(*n), kind)),
            );
        }
        let [id] = values else {
            return None;
        };
        let v = child(*id);
        let n = s.node(*id);
        if let Some(ok) = self.numeric_collection_binding(at, names, v, depth + 1) {
            return Some(ok);
        }
        if !s.node(at.node).mutable && !s.node(at.node).immutable {
            if let [name] = names {
                if self.r.logical_constant_type(v).is_some() || self.shapes.folded_number(v) {
                    self.coverage.checked(v);
                    return Some(self.bind(s.text(*name), Local::NumberConstant));
                }
                if n.kind == "Ident" {
                    if let Some(rational) = self.number_type(v) {
                        return Some(self.bind(s.text(*name), Local::BigType(rational)));
                    }
                }
                if let Some(k @ Local::BigFieldType(_)) = self.number_record(v, depth + 1) {
                    return Some(self.bind(s.text(*name), k));
                }
            }
            return None;
        }
        if n.kind == "Call" {
            let callee = child(s.role(*id, "callee")?);
            let args = s.group(*id, "args");
            let member = match s.text(callee.node).rsplit('.').next() {
                Some("parse_integer" | "parse_rational" | "to_string" | "try_set_fraction") => {
                    self.big_member(v)
                }
                _ => None,
            };
            if let [num, status] = names {
                let constructor = self.number_type(callee);
                let kind = if constructor.is_some() {
                    Local::Big
                } else if matches!(member.as_deref(), Some("parse_integer" | "parse_rational")) {
                    Local::LibraryBig
                } else {
                    return None;
                };
                if !(args.len() == 1 || constructor == Some(true) && args.len() == 2)
                    || !args
                        .iter()
                        .all(|&arg| self.static_text(child(arg), depth + 1))
                {
                    return Some(false);
                }
                self.uses_runtime = true;
                self.coverage.checked(v);
                return Some(
                    self.bind(s.text(*num), kind) && self.bind(s.text(*status), Local::Scalar),
                );
            }
            if let [name] = names {
                if self.registry.is_some()
                    && s.text(callee.node).ends_with("aprintf")
                    && self.r.library_member(callee, "core:fmt").as_deref() == Some("aprintf")
                    && !n.spans.contains_key("ellipsis")
                    && matches!(args, [fmt, rest @ ..] if !rest.is_empty()
                        && literal_format(s, *fmt, rest.len(), &['v', 'd', 's'])
                        && rest.iter().all(|&arg| self.logical_operand(child(arg),depth+1)))
                {
                    // Each argument is read synchronously. The enclosing call
                    // returns a separate owned string, never an argument view.
                    self.coverage.checked(v);
                    self.numeric_formats.insert(v);
                    return Some(self.bind(s.text(*name), Local::OwnedText));
                }
                if member.as_deref() == Some("to_string")
                    && matches!(args,[arg] if self.live_number(child(*arg),depth+1))
                {
                    self.coverage.checked(v);
                    return Some(self.bind(s.text(*name), Local::OwnedText));
                }
                if member.as_deref() == Some("try_set_fraction") && self.set_fraction(v, depth + 1)
                {
                    self.coverage.checked(v);
                    return Some(self.bind(s.text(*name), Local::Scalar));
                }
            }
        }
        let [name] = names else {
            return None;
        };
        if n.kind == "Unary" && n.op == "&" {
            let owner = child(s.role(*id, "expr")?);
            if self.local(owner, Local::Big) {
                return Some(self.bind(s.text(*name), Local::BigAddress(owner)));
            }
        }
        if n.kind == "Compound" {
            if let Some(method) = self.number_callback(v, depth + 1) {
                return Some(self.bind(s.text(*name), method));
            }
        }
        if let Some(k) = self.number_record(v, depth + 1) {
            self.uses_runtime = true;
            return Some(self.bind(s.text(*name), k));
        }
        if !matches!(
            n.kind.as_str(),
            "Ident"
                | "Call"
                | "Run"
                | "Selector"
                | "Binary"
                | "Unary"
                | "Paren"
                | "Index"
                | "SwitchExpr"
                | "Ternary"
                | "OrElse"
                | "Other"
        ) {
            return None;
        }
        if !self.uses_runtime
            && !matches!(
                n.kind.as_str(),
                "Call" | "Run" | "Ident" | "Paren" | "Other" | "OrElse" | "SwitchExpr" | "Ternary"
            )
        {
            return None;
        }
        let kind = match self.numeric(v, depth + 1)? {
            Form::Logical => Local::Big,
            Form::Header if n.kind == "Call" => {
                self.collection_results.push((at, v));
                Local::LibraryBig
            }
            _ => return None,
        };
        self.uses_runtime = true;
        self.coverage.checked(v);
        Some(self.bind(s.text(*name), kind))
    }
    fn set_fraction(&mut self, v: Ref, depth: usize) -> bool {
        let s = &self.r.sources[v.file];
        let [dst, args @ ..] = s.group(v.node, "args") else {
            return false;
        };
        s.node(*dst).op == "&"
            && s.role(*dst, "expr").is_some_and(|node| {
                self.local(Ref { node, ..v }, Local::Big)
                    || self.local(Ref { node, ..v }, Local::LibraryBig)
            })
            && args.len() == 2
            && self.numeric_arguments(v, args, depth + 1)
    }
    pub(super) fn number_action(
        &mut self,
        at: Ref,
        v: Ref,
        defer: bool,
        depth: usize,
    ) -> Option<bool> {
        let s = &self.r.sources[v.file];
        let c = Ref {
            node: s.role(v.node, "callee")?,
            ..v
        };
        if !self.uses_runtime || s.node(v.node).kind != "Call" {
            return None;
        }
        if let Some(ok) = self.container_action(at, v, c, defer, depth + 1) {
            return Some(ok);
        }
        let native = match s.text(c.node).rsplit('.').next()? {
            "set_fraction" if !defer && self.big_member(v).as_deref() == Some("set_fraction") => {
                return Some(self.set_fraction(v, depth + 1))
            }
            "destroy" if self.big_member(v).as_deref() == Some("destroy") => true,
            "delete" if self.r.native_builtin(c, "delete") => false,
            _ => return None,
        };
        let [a] = s.group(v.node, "args") else {
            return None;
        };
        let value = if native {
            if s.node(*a).kind != "Unary" || s.node(*a).op != "&" {
                return Some(false);
            }
            Ref {
                node: s.role(*a, "expr")?,
                ..at
            }
        } else {
            Ref { node: *a, ..at }
        };
        let owner = if self.local(value, Local::Big) || self.local(value, Local::LibraryBig) {
            value
        } else if !native {
            self.number_field(value, true)?
        } else {
            return None;
        };
        let name = s.text(owner.node);
        if self
            .declaration_block(owner)
            .is_none_or(|b| b.file != at.file || Some(b.node) != s.node(at.node).parent)
            || self.deferred.contains(name)
        {
            return Some(false);
        }
        self.record_number_cleanup(owner, at);
        if defer {
            self.deferred.insert(name.to_owned());
        } else {
            self.locals.insert(name.to_owned(), Local::ReleasedBig);
        }
        Some(true)
    }

    // Preserve the existing owner on break, otherwise require a fresh
    // logical value or numeric operand. Do not skip statement prefixes.
    pub(super) fn number_switch(
        &mut self,
        at: Ref,
        arity: usize,
        assign: bool,
        depth: usize,
    ) -> bool {
        self.numeric_arms(at, arity, assign, depth) == Some(true)
    }

    fn numeric_arms(&mut self, at: Ref, arity: usize, assign: bool, depth: usize) -> Option<bool> {
        if !self.step(at, depth) {
            return None;
        }
        let s = &self.r.sources[at.file];
        let child = |node| Ref { node, ..at };
        let from = |v: &Json| s.at(Span::from_wire(v)?, at.node).map(child);
        let subject = s.role(at.node, "selector").map(child);
        if let Some(v) = subject {
            if !self.big_operand(v, depth + 1) {
                return None;
            }
        }
        let mut logical = false;
        let phase = self.window;
        for arm in s.node(at.node).data["cases"].as_array()? {
            if !arm["statements"].as_array()?.is_empty() {
                return None;
            }
            for m in arm["matches"].as_array()? {
                let v = from(m)?;
                let n = s.node(v.node);
                if !self.isolate_flags(|c| {
                    if subject.is_none() {
                        return c.assertion_operand(v, depth + 1);
                    }
                    if n.kind == "Binary" && matches!(n.op.as_str(), "..<" | "..=") {
                        return ["left", "right"].iter().all(|k| {
                            s.role(v.node, k)
                                .is_some_and(|id| c.big_operand(child(id), depth + 1))
                        });
                    }
                    if n.kind == "CaseComparison" {
                        return s
                            .role(v.node, "expr")
                            .is_some_and(|id| c.big_operand(child(id), depth + 1));
                    }
                    c.big_operand(v, depth + 1)
                }) || phase != self.window
                {
                    return None;
                }
            }
            let res = from(&arm["result"])?;
            let n = s.node(res.node);
            if !self.step(res, depth + 1) {
                return None;
            }
            if assign && n.kind == "SwitchBreak" {
                continue;
            }
            if n.kind == "Call"
                && self
                    .r
                    .native_builtin(child(s.role(res.node, "callee")?), "panic")
                && matches!(s.group(res.node,"args"),[m] if s.node(*m).kind=="Literal" && s.node(*m).op=="string")
            {
                continue;
            }
            let slots = if n.kind == "SwitchResults" {
                s.group(res.node, "args")
            } else {
                std::slice::from_ref(&res.node)
            };
            if slots.len() != arity
                || !self.isolate_flags(|c| {
                    slots
                        .iter()
                        .all(|&node| match c.numeric(child(node), depth + 2) {
                            Some(Form::Logical) => {
                                logical = true;
                                true
                            }
                            Some(Form::Native) => true,
                            _ => false,
                        })
                })
                || self.window != phase
            {
                return None;
            }
        }
        if !logical && !assign {
            return None;
        }
        self.coverage.checked(at);
        Some(true)
    }

    // A generic call in an assertion may have a different specialization
    // from a preceding call returning a big owner. Only accept a single
    // read-only native formula here. No calls or effects can be elided.
    pub(super) fn native_formula(&mut self, p: Ref, at: Ref, depth: usize) -> bool {
        let s = &self.r.sources[p.file];
        let caller = &self.r.sources[at.file];
        let Some(body) = s.role(p.node, "body") else {
            return false;
        };
        let [stmt] = s.node(body).children.as_ref() else {
            return false;
        };
        let [value] = s.group(*stmt, "values") else {
            return false;
        };
        let args = caller.group(at.node, "args");
        if s.node(*stmt).kind != "Return"
            || procedure_directive(s.text(p.node))
            || !args
                .iter()
                .all(|&node| self.assertion_operand(Ref { node, ..at }, depth + 1))
        {
            return false;
        }
        let Some(bindings) = self.shapes.specialization(p, at) else {
            return false;
        };
        if !bindings
            .values()
            .all(|t| matches!(t, crate::semantics::Type::Scalar { .. }))
        {
            return false;
        }
        let Some(params) = s.role(p.node, "type").and_then(|ty| s.role(ty, "params")) else {
            return false;
        };
        let mut names = HashSet::new();
        for &f in s.node(params).children.iter() {
            if s.role(f, "default").is_some()
                || !s.group(f, "attributes").is_empty()
                || !s.role(f, "type").is_some_and(|ty| {
                    s.node(ty).kind == "PolyType" && s.role(ty, "specialization").is_none()
                })
            {
                return false;
            }
            names.extend(s.group(f, "names").iter().map(|&n| s.text(n)));
        }
        names.len() == args.len()
            && Self::number_formula(self, Ref { node: *value, ..p }, &names, depth + 1)
    }
    pub(super) fn number_formula(
        c: &mut Check<'_, '_>,
        at: Ref,
        names: &HashSet<&str>,
        depth: usize,
    ) -> bool {
        if !c.step(at, depth) {
            return false;
        }
        let s = &c.r.sources[at.file];
        let n = s.node(at.node);
        match n.kind.as_str() {
            "Ident" => names.contains(s.text(at.node)),
            "Literal" => matches!(n.op.as_str(), "integer" | "float"),
            "Binary" if matches!(n.op.as_str(), "+" | "-" | "*" | "/" | "%") => {
                ["left", "right"].iter().all(|k| {
                    s.role(at.node, k).is_some_and(|node| {
                        Self::number_formula(c, Ref { node, ..at }, names, depth + 1)
                    })
                })
            }
            _ => false,
        }
    }

    // Only credit a release whose registration cannot be skipped between
    // acquiring the binding and reaching this statement. Keep the lifecycle
    // proof separate from the safety of a read.
    pub(super) fn record_number_cleanup(&mut self, owner: Ref, stmt: Ref) {
        if self.coverage.reclaimed.is_empty() && self.collection_results.is_empty() {
            return;
        }
        let s = &self.r.sources[stmt.file];
        let Some(id) = self.r.symbol(owner) else {
            return;
        };
        let decl = self.r.symbols[id].reference;
        if !self.reaches_number_cleanup(decl, stmt) {
            return;
        }
        self.number_cleanups.insert(decl);
        // An exact local binding proved to be a logical owner also
        // covers implicit copies, arithmetic, and reconstructed values.
        // A checked one-number record clone owns a separate logical number.
        // Only the verified destroy of its direct binding can discharge that
        // call. A shallow record header cannot enter container_action here.
        let cloned_record = matches!(self.locals.get(s.text(owner.node)), Some(Local::BigField(..)))
            && s.group(decl.node, "values").first().is_some_and(|&node| {
                s.node(node).kind == "Call" && s.role(node, "callee").is_some_and(|callee| {
                    crate::evaluation::library_member(self.r, Ref {node: callee, ..decl}, "thor:pure").as_deref()
                        == Some("clone")
                })
            });
        if (self.local(owner, Local::Big) || cloned_record) && s.group(decl.node, "names").len() == 1 {
            if let [node] = s.group(decl.node, "values") {
                let site = Ref {
                    node: *node,
                    ..decl
                };
                if let Some(credit @ None) = self.coverage.reclaimed.get_mut(&site) {
                    *credit = Some(true);
                    self.coverage.checked(site);
                }
            }
        }
    }
    pub(super) fn reaches_number_cleanup(&mut self, start: Ref, stmt: Ref) -> bool {
        let s = &self.r.sources[stmt.file];
        let Some(block) = s.node(stmt.node).parent else {
            return false;
        };
        if start.file != stmt.file
            || s.node(block).kind != "Block"
            || s.node(start.node).parent != Some(block)
        {
            return false;
        }
        // Do not rescan the block prefix for each new owner.
        let statements = &s.node(block).children;
        let start = statements
            .partition_point(|&node| s.node(node).span.start <= s.node(start.node).span.start);
        // Reuse the most recent verified straight-line interval of this
        // block. The proof concerns syntax only, never the liveness of a slot.
        let end =
            statements.partition_point(|&n| s.node(n).span.start < s.node(stmt.node).span.start);
        if end < start || statements.get(end) != Some(&stmt.node) {
            return false;
        }
        let key = Ref {
            node: block,
            ..stmt
        };
        let (lo, hi) = self
            .cleanup_runs
            .get(&key)
            .copied()
            .unwrap_or((start, start));
        let overlap = lo <= end && start <= hi;
        for i in (start..end.min(lo)).chain(start.max(hi)..end) {
            let n = statements[i];
            if !self.step(Ref { node: n, ..stmt }, 1) {
                return false;
            }
            if !matches!(
                s.node(n).kind.as_str(),
                "ExpressionStatement" | "Declaration" | "Assignment" | "Defer"
            ) && !comment_group(s, n)
            {
                return false;
            }
        }
        self.cleanup_runs.insert(
            key,
            if overlap {
                (lo.min(start), hi.max(end))
            } else {
                (start, end)
            },
        );
        true
    }

    pub(super) fn finish_numbers(&mut self) {
        self.finish_collections();
        if self.coverage.reclaimed.is_empty() {
            return;
        }
        let mut candidates: Vec<_> = self
            .coverage
            .reclaimed
            .iter()
            .filter_map(|(&site, v)| v.is_none().then_some(site))
            .collect();
        // Cleanup proofs share a work budget, so visit sites in source order.
        candidates.sort_unstable();
        for at in candidates {
            let s = &self.r.sources[at.file];
            if s.node(at.node).kind != "Call" {
                continue;
            }
            let Some(callee) = s.role(at.node, "callee") else {
                continue;
            };
            let logical = self.r.logical_type(Ref { node: callee, ..at }).is_some();
            if !logical
                && !matches!(
                    self.big_member(at).as_deref(),
                    Some(
                        "parse_integer"
                            | "parse_rational"
                            | "fraction"
                            | "clone"
                            | "numerator"
                            | "denominator"
                    )
                )
            {
                continue;
            }
            if self.number_cleanup_proved(at, logical) {
                self.coverage.checked(at);
                self.coverage.reclaimed.insert(at, Some(true));
            }
        }
    }
    fn number_cleanup_proved(&mut self, at: Ref, logical: bool) -> bool {
        let s = &self.r.sources[at.file];
        let checked = !self.coverage.pending.contains(&at);
        let mut temporary = false;
        for (d, node) in s.ancestors(at.node).enumerate() {
            let ancestor = Ref { node, ..at };
            if !self.step(ancestor, d + 1) {
                return false;
            }
            match s.node(node).kind.as_str() {
                "Procedure" => return false,
                "Declaration" => {
                    if self.number_cleanups.contains(&ancestor) && checked {
                        return true;
                    }
                    if !logical {
                        return false;
                    }
                    if !s.node(node).mutable
                        && !s.node(node).immutable
                        && matches!(s.group(node,"values"),[v] if self.shapes.constant_number(Ref{node:*v,..at},d+1)==Some(true))
                    {
                        return true;
                    }
                    return false;
                }
                "Compound" if logical && checked && s.group(node, "elems").len() == 1 => {}
                "CompileSwitchExpr"
                    if logical && self.r.logical_constant_type(ancestor).is_some() =>
                {
                    return true
                }
                "Call" if logical && self.shapes.folded_number(ancestor) => return true,
                "Assignment" => {
                    if checked && logical {
                        if let [dest] = s.group(node, "lhs") {
                            if s.node(*dest).kind == "Selector" {
                                let base = s.role(*dest, "expr").map(|node| Ref { node, ..at });
                                return base.and_then(|root| self.r.symbol(root)).is_some_and(
                                    |id| {
                                        self.number_cleanups.contains(&self.r.symbols[id].reference)
                                    },
                                );
                            }
                        }
                    }
                    return checked
                        && logical
                        && matches!(s.group(node,"lhs"),[dest] if
                        self.r.symbol(Ref{node:*dest,..at}).is_some_and(|i|self.number_cleanups.contains(&self.r.symbols[i].reference)));
                }
                "Run" if logical && self.shapes.folded_number(ancestor) => return true,
                "Interpolation" if logical && checked => return true,
                "Call" if logical && checked && self.numeric_formats.contains(&ancestor) => {
                    return true
                }

                "Call" | "Binary" | "Selector" | "Unary" => temporary = true,
                "Paren" | "FieldValue" | "SwitchExpr" => {}
                "ExpressionStatement" => return logical && temporary && checked,
                _ => return false,
            }
        }
        false
    }
}
