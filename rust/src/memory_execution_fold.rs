//! Evaluate a read-only recursive reduction once per live record, even when
//! several edges reach it. A memo belongs to one synchronous call. The next
//! call sees fresh liveness, links and scalar contents.
use super::*;

enum Term {
    Number(Ref, i32),
    Field(Ref),
    Recur(Ref),
    Op(Ref, Box<Term>, Box<Term>),
}

struct Fold {
    nil: i32,
    body: Term,
    memo: HashMap<usize, Option<i32>>,
}

impl Execution<'_, '_> {
    pub(super) fn reduction(
        &mut self,
        p: Ref,
        args: &[Value],
        body: Ref,
        d: usize,
    ) -> Result<Option<Value>> {
        let [Value::Pointer(Some(root))] = args else {
            return Ok(None);
        };
        let s = &self.r.sources[p.file];
        let at = |node| Ref { node, ..p };
        let [guard, ret] = s.node(body.node).children.as_ref() else {
            return Ok(None);
        };
        if s.node(p.node).data["pure"] == true
            || s.node(*guard).kind != "If"
            || s.role(*guard, "else").is_some()
            || s.role(*guard, "init").is_some()
            || s.node(*ret).kind != "Return"
        {
            return Ok(None);
        }
        let sig = self.field(p, "type")?;
        let Some(results) = self.role(sig, "results") else {
            return Ok(None);
        };
        let [out] = s.node(results.node).children.as_ref() else {
            return Ok(None);
        };
        let [input] = s.node(self.field(sig, "params")?.node).children.as_ref() else {
            return Ok(None);
        };
        let [param] = s.group(*input, "names") else {
            return Ok(None);
        };
        if !s.group(*out, "names").is_empty()
            || !s
                .role(*out, "type")
                .is_some_and(|n| self.r.native_builtin(at(n), "int"))
            || !s
                .role(*input, "type")
                .is_some_and(|n| s.node(n).kind == "PointerType")
        {
            return Ok(None);
        }
        let Some(sym) = self.r.symbol(at(*param)) else {
            return Ok(None);
        };
        let test = self.field(at(*guard), "cond")?;
        if self.kind(test) != "Binary" || s.node(test.node).op != "==" {
            return Ok(None);
        }
        let l = self.field(test, "left")?;
        let r = self.field(test, "right")?;
        let is_param = |v| self.kind(v) == "Ident" && self.r.symbol(v) == Some(sym);
        if !(is_param(l) && self.r.native_builtin(r, "nil")
            || is_param(r) && self.r.native_builtin(l, "nil"))
        {
            return Ok(None);
        }
        let block = self.field(at(*guard), "body")?;
        let [base] = s.node(block.node).children.as_ref() else {
            return Ok(None);
        };
        let [zero] = s.group(*base, "values") else {
            return Ok(None);
        };
        let [expr] = s.group(*ret, "values") else {
            return Ok(None);
        };
        if self.kind(block) != "Block"
            || s.node(*base).kind != "Return"
            || s.node(*zero).kind != "Literal"
            || s.node(*zero).op != "integer"
        {
            return Ok(None);
        }
        let Ok(nil) = s.text(*zero).parse::<i32>() else {
            return Ok(None);
        };
        let mut recursive = false;
        let Some(term) = self.reduction_term(at(*expr), p, sym, d + 1, &mut recursive)? else {
            return Ok(None);
        };
        if !recursive {
            return Ok(None);
        }
        let mut fold = Fold {
            nil,
            body: term,
            memo: HashMap::new(),
        };
        let result = self.reduce_node(
            Some(*root),
            at(*expr),
            d,
            &fold.body,
            fold.nil,
            &mut fold.memo,
        )?;
        Ok(Some(Value::Int(result)))
    }

    fn reduction_term(
        &mut self,
        x: Ref,
        p: Ref,
        sym: usize,
        d: usize,
        recursive: &mut bool,
    ) -> Result<Option<Term>> {
        self.step(x, d)?;
        let s = &self.r.sources[x.file];
        let at = |node| Ref { node, ..x };
        let field = |v: Ref| {
            s.node(v.node).kind == "Selector"
                && s.node(v.node).op == "."
                && s.role(v.node, "expr")
                    .is_some_and(|e| s.node(e).kind == "Ident" && self.r.symbol(at(e)) == Some(sym))
                && s.role(v.node, "field")
                    .is_some_and(|f| s.node(f).kind == "Ident")
        };
        Ok(match self.kind(x) {
            "Literal" if s.node(x.node).op == "integer" => {
                self.text(x).parse().ok().map(|n| Term::Number(x, n))
            }
            "Selector" if field(x) => Some(Term::Field(x)),
            "Paren" => self.reduction_term(self.field(x, "expr")?, p, sym, d + 1, recursive)?,
            "Call" if !s.node(x.node).spans.contains_key("ellipsis") => {
                let [arg] = s.group(x.node, "args") else {
                    return Ok(None);
                };
                let callee = self.field(x, "callee")?;
                if self.kind(callee) != "Ident"
                    || !field(at(*arg))
                    || self
                        .r
                        .symbol(callee)
                        .and_then(|id| self.procedures.get(&self.r.symbols[id].reference))
                        != Some(&p)
                {
                    return Ok(None);
                }
                *recursive = true;
                Some(Term::Recur(at(*arg)))
            }
            "Binary" if matches!(s.node(x.node).op.as_str(), "+" | "-" | "*") => {
                let Some(a) =
                    self.reduction_term(self.field(x, "left")?, p, sym, d + 1, recursive)?
                else {
                    return Ok(None);
                };
                let Some(b) =
                    self.reduction_term(self.field(x, "right")?, p, sym, d + 1, recursive)?
                else {
                    return Ok(None);
                };
                Some(Term::Op(x, Box::new(a), Box::new(b)))
            }
            _ => None,
        })
    }

    fn reduce_node(
        &mut self,
        id: Option<usize>,
        site: Ref,
        d: usize,
        body: &Term,
        nil: i32,
        memo: &mut HashMap<usize, Option<i32>>,
    ) -> Result<i32> {
        self.step(site, d)?;
        let Some(id) = id else { return Ok(nil) };
        if let Some(result) = memo.get(&id) {
            return result.ok_or_else(||self.gap(site,"The recursive traversal returned to an active node. A cycle needs a stopping condition or a visited set."));
        }
        memo.insert(id, None);
        let result = self.reduce_term(id, d, body, body, nil, memo)?;
        memo.insert(id, Some(result));
        Ok(result)
    }

    fn reduce_term(
        &mut self,
        id: usize,
        d: usize,
        t: &Term,
        body: &Term,
        nil: i32,
        memo: &mut HashMap<usize, Option<i32>>,
    ) -> Result<i32> {
        match t {
            Term::Number(site, n) => {
                self.step(*site, d)?;
                Ok(*n)
            }
            Term::Field(site) | Term::Recur(site) => {
                self.step(*site, d)?;
                self.record_pointer(*site, Value::Pointer(Some(id)))?;
                let name = self.text(self.field(*site, "field")?);
                let value = self.fold_field(id, name).ok_or_else(|| {
                    self.gap(*site, "The recursive field is outside the record layout.")
                })?;
                self.coverage.checked(*site);
                match (t, value) {
                    (Term::Field(_), Value::Int(n)) => Ok(n),
                    (Term::Recur(_), Value::Pointer(child)) => {
                        self.reduce_node(child, *site, d + 1, body, nil, memo)
                    }
                    _ => Err(self.gap(
                        *site,
                        "This recursive reduction needs a known integer field or a live link.",
                    )),
                }
            }
            Term::Op(site, a, b) => {
                self.step(*site, d)?;
                let x = self.reduce_term(id, d + 1, a, body, nil, memo)?;
                let y = self.reduce_term(id, d + 1, b, body, nil, memo)?;
                match self.s(*site).node(site.node).op.as_str() {
                    "+" => x.checked_add(y),
                    "-" => x.checked_sub(y),
                    _ => x.checked_mul(y),
                }
                .ok_or_else(|| {
                    self.gap(
                        *site,
                        "The recursive result exceeds the concrete integer range.",
                    )
                })
            }
        }
    }
}
