//! Reviewed basic effects for the ordinary lifetime pass. Only use flat
//! result models for plain elements. Fall back to the procedure body for
//! other specializations, allocators or user callbacks.
use super::*;

impl Analysis<'_, '_> {
    pub(super) fn basic_call(
        &mut self,
        state: &mut State,
        f: &Frame,
        at: Ref,
        args: &[Ref],
        vs: &[Value],
        name: &str,
    ) -> Option<Vec<Value>> {
        let &arg = args.first()?;
        let one = || Some(vec![Value::default()]);
        let pair = || Some(vec![Value::default(), Value::default()]);
        if self.kind(arg) == "FieldValue" {
            return None;
        }
        match (name, args) {
            ("sum", [_]) if matches!(base(&self.typ(arg, f)),Type::Slice(t) if t.big_name().is_some()) =>
            {
                // big.sum reads the elements and returns an independent logical
                // value. The caller still owns that result.
                let ty = self.typ(arg, f);
                self.consume(state, &vs[0], at, &ty, 0);
                one()
            }
            ("table", [_]) if !self.custom_formatting && !self.custom_io => {
                let ty = self.typ(arg, f);
                let Type::Slice(elem) = base(&ty) else {
                    return None;
                };
                let fields = self.r.record_fields(elem);
                if fields.is_empty()
                    || !fields.iter().all(|(_, t)| {
                        t.big_name().is_some()
                            || t.numeric()
                            || matches!(base(t),Type::String{name,..} if name=="string")
                    })
                {
                    return None;
                }
                // Only the default formatting of a nonempty flat schema. Read
                // every reachable text field before returning the owned text.
                self.consume(state, &vs[0], at, &ty, 0);
                Some(vec![self.allocate(
                    state,
                    f,
                    at,
                    state.allocator.clone(),
                    Value::default(),
                )])
            }
            (n, [_]) if crate::memory_contracts::basic_parser(n) => {
                self.direct(state, &vs[0], at);
                pair()
            }
            ("random", [_, rest @ ..])
                if rest.len() <= 2
                    && !self.custom_random
                    && rest.iter().all(|v| self.kind(*v) != "FieldValue") =>
            {
                one()
            }
            ("ord" | "chr", [_]) => {
                self.direct(state, &vs[0], at);
                one()
            }
            ("hash" | "try_hash", _) => {
                let ty = self.typ(arg, f);
                if !matches!(base(&ty), Type::Slice(t)|Type::Dynamic(t)|Type::Array{elem:t,..}|Type::Fixed{elem:t,..} if t.numeric())
                    && !matches!(base(&ty),Type::String{name,..} if name=="string")
                    && !ty.numeric()
                {
                    return None;
                }
                self.direct(state, &vs[0], at);
                if name == "hash" {
                    one()
                } else {
                    pair()
                }
            }
            ("range", [_] | [_, _] | [_, _, _])
                if args
                    .iter()
                    .all(|&v| self.kind(v) != "FieldValue" && self.typ(v, f).numeric()) =>
            {
                // Ranges have no backing store for a zero step, equal
                // endpoints or an inconsistent direction.
                let mut bounds = [0i128, 0, 1];
                let first = usize::from(args.len() == 1);
                for (index, &v) in args.iter().enumerate() {
                    let Some(Constant::Integer(x)) = self.r.constant_value(v, &f.bindings, None)
                    else {
                        return None;
                    };
                    bounds[first + index] = i64::try_from(x).ok()? as i128;
                }
                let [lo, hi, step] = bounds;
                if !(step > 0 && lo < hi || step < 0 && lo > hi) {
                    return one();
                }
                Some(vec![self.allocate(
                    state,
                    f,
                    at,
                    state.allocator.clone(),
                    Value::default(),
                )])
            }
            ("clone", [_]) => {
                // The temporary allocation is internal. The value, including
                // every reference in it, remains a shallow copy.
                Some(vec![vs[0].clone(), Value::default()])
            }
            ("to_slice" | "to_set", [_]) | ("fmap" | "filter", [_, _]) => {
                let ty = self.typ(arg, f);
                if !matches!(base(&ty),Type::Slice(t)|Type::Set(t)|Type::Array{elem:t,..}|Type::Fixed{elem:t,..}|Type::Dynamic(t) if t.numeric())
                {
                    return None;
                }
                if args.len() == 2 && !self.basic_scalar_callback(args[1]) {
                    return None;
                }
                self.direct(state, &vs[0], at);
                let owned = self.allocate(state, f, at, state.allocator.clone(), Value::default());
                Some(if name == "fmap" {
                    vec![owned, Value::default()]
                } else {
                    vec![owned]
                })
            }
            ("join", [_] | [_, _]) | ("table", [_]) => {
                if args.len() == 2 && self.kind(args[1]) == "FieldValue" {
                    return None;
                }
                let ty = self.typ(arg, f);
                if name == "table" {
                    let Type::Slice(elem) = base(&ty) else {
                        return None;
                    };
                    if !matches!(base(elem), Type::Struct(_))
                        || !self.r.shared_record_fields(elem).iter().all(|(_, v)| {
                            v.numeric() || matches!(base(v),Type::String{name,..} if name=="string")
                        })
                    {
                        return None;
                    }
                }
                self.consume(state, &vs[0], at, &ty, 0);
                if let Some(sep) = vs.get(1) {
                    self.direct(state, sep, at)
                }
                let owned = self.allocate(state, f, at, state.allocator.clone(), Value::default());
                Some(if name == "join" {
                    vec![owned, Value::default()]
                } else {
                    vec![owned]
                })
            }
            _ => None,
        }
    }

    // A small scalar expression has no loop-carried effects to summarize.
    // Deliberately leave indirect calls and free names to normal analysis.
    fn basic_scalar_callback(&self, p: Ref) -> bool {
        let s = &self.r.sources[p.file];
        let Some(body) = s.role(p.node, "body") else {
            return false;
        };
        let Some(sig) = s.role(p.node, "type") else {
            return false;
        };
        let Some(params) = s.role(sig, "params") else {
            return false;
        };
        let [field] = s.node(params).children.as_ref() else {
            return false;
        };
        let [name] = s.group(*field, "names") else {
            return false;
        };
        let [ret] = s.node(body).children.as_ref() else {
            return false;
        };
        let [expr] = s.group(*ret, "values") else {
            return false;
        };
        s.node(p.node).kind == "Procedure"
            && s.node(body).kind == "Block"
            && s.node(*ret).kind == "Return"
            && s.role(*field, "default").is_none()
            && s.group(*field, "attributes").is_empty()
            && s.node(*expr).kind == "Binary"
            && matches!(
                s.node(*expr).op.as_str(),
                "+" | "-" | "*" | "/" | "%" | "<" | ">" | "<=" | ">=" | "==" | "!="
            )
            && ["left", "right"].iter().all(|k| {
                s.role(*expr, k)
                    .is_some_and(|v| match s.node(v).kind.as_str() {
                        "Literal" => matches!(s.node(v).op.as_str(), "integer" | "float" | "rune"),
                        "Ident" => s.text(v) == s.text(*name) && s.text(v) != "_",
                        _ => false,
                    })
            })
    }
}
