//! Source-order switch edges. Subject and tested matches execute once; default
//! and fallthrough are separate edges, never sequential execution of all arms.
use super::*;

struct Arm {
    matches: Vec<Ref>,
    body: Ref,
    expression: bool,
}

impl Check<'_, '_> {
    fn switch_arms(&self, at: Ref) -> Vec<Arm> {
        let source = &self.r.sources[at.file];
        if let Some(cases) = source.node(at.node).data["cases"].as_array() {
            let arms = cases
                .iter()
                .filter_map(|case| {
                    let node = |value: &Json| {
                        crate::ast::Span::from_wire(value)
                            .and_then(|span| source.at(span, at.node))
                            .map(|node| Ref { node, ..at })
                    };
                    Some(Arm {
                        matches: case["matches"]
                            .as_array()
                            .into_iter()
                            .flatten()
                            .filter_map(node)
                            .collect(),
                        body: node(&case["result"])?,
                        expression: true,
                    })
                })
                .collect::<Vec<_>>();
            if arms.len() == cases.len() {
                return arms;
            }
        }
        source
            .descendants(at.node)
            .filter(|node| {
                source.node(*node).kind == "Case"
                    && source.ancestors(*node).find(|parent| {
                        matches!(
                            source.node(*parent).kind.as_str(),
                            "Switch" | "CompileSwitch" | "TypeSwitch"
                        )
                    }) == Some(at.node)
            })
            .map(|node| {
                let body = Ref { node, ..at };
                Arm {
                    matches: self.group(body, "types"),
                    body,
                    expression: false,
                }
            })
            .collect()
    }

    fn case_known(&mut self, subject: Option<Ref>, operand: Ref, frame: &Frame) -> Option<bool> {
        let Some(subject) = subject else {
            return self.r.context_condition(operand, &frame.bindings);
        };
        let comparison = self.kind(operand) == "CaseComparison";
        let value = if comparison {
            self.role(operand, "expr")?
        } else {
            operand
        };
        if self.r.denotes_type(subject) && self.r.denotes_type(value) {
            let a = self.typ(subject, frame);
            let b = self.typ(value, frame);
            if !matches!(a, Type::Unknown | Type::Generic)
                && !matches!(b, Type::Unknown | Type::Generic)
            {
                return Some(a == b);
            }
        }
        let a = self.r.constant_value(subject, &frame.bindings, None)?;
        let expected = if let Constant::Enum(owner, _) = &a {
            Some(Type::Enum(*owner))
        } else {
            None
        };
        let op = if comparison {
            self.r.sources[operand.file].node(operand.node).op.clone()
        } else {
            "==".into()
        };
        if self.kind(value) == "Binary"
            && matches!(
                self.r.sources[value.file].node(value.node).op.as_str(),
                ".." | "..<" | "..="
            )
        {
            let low = self.role(value, "left")?;
            let high = self.role(value, "right")?;
            let ordinal = |value| match value {
                Constant::Integer(n) | Constant::Enum(_, n) => Some(n),
                _ => None,
            };
            let a = ordinal(a)?;
            let low = ordinal(
                self.r
                    .constant_value(low, &frame.bindings, expected.as_ref())?,
            )?;
            let high = ordinal(
                self.r
                    .constant_value(high, &frame.bindings, expected.as_ref())?,
            )?;
            return Some(
                a >= low
                    && if self.r.sources[value.file].node(value.node).op == "..=" {
                        a <= high
                    } else {
                        a < high
                    },
            );
        }
        let b = self
            .r
            .constant_value(value, &frame.bindings, expected.as_ref())?;
        match op.as_str() {
            "==" => Some(a == b),
            "!=" => Some(a != b),
            _ => {
                let ordinal = |value| match value {
                    Constant::Integer(n) | Constant::Enum(_, n) => Some(n),
                    _ => None,
                };
                let a = ordinal(a)?;
                let b = ordinal(b)?;
                Some(match op.as_str() {
                    "<" => a < b,
                    "<=" => a <= b,
                    ">" => a > b,
                    ">=" => a >= b,
                    _ => return None,
                })
            }
        }
    }

    fn case_effect(&mut self, state: &mut State, frame: &mut Frame, operand: Ref, depth: usize) {
        if self.kind(operand) == "CaseComparison" {
            if let Some(expr) = self.role(operand, "expr") {
                self.expr(state, frame, expr, depth + 1);
            }
        } else if self.kind(operand) == "Binary"
            && matches!(
                self.r.sources[operand.file].node(operand.node).op.as_str(),
                ".." | "..<" | "..="
            )
        {
            for role in ["left", "right"] {
                if let Some(expr) = self.role(operand, role) {
                    self.expr(state, frame, expr, depth + 1);
                }
            }
        } else {
            self.expr(state, frame, operand, depth + 1);
        }
    }

    pub(super) fn switch(
        &mut self,
        state: State,
        frame: &mut Frame,
        at: Ref,
        tail: bool,
        depth: usize,
    ) -> Vec<Exit> {
        let (active, mut outward) = self.after_init(state, frame, at, depth);
        if !outward.is_empty() && matches!(self.kind(at), "SwitchExpr" | "CompileSwitchExpr") {
            self.gap(at, "control transfer from a switch expression initializer needs an enclosing exit");
        }
        let Some(mut state) = active else { return outward; };
        let subject = self.role(at, "selector").or_else(|| self.role(at, "expr"));
        let switched = subject.map(|expr| self.expr(&mut state, frame, expr, depth + 1));
        let arms = self.switch_arms(at);
        if arms.is_empty() {
            self.gap(at, "switch arm metadata is unavailable");
        }
        let compile = matches!(self.kind(at), "CompileSwitch" | "CompileSwitchExpr");
        let mut rest = Some(state);
        let mut entries: Vec<Option<State>> = vec![None; arms.len()];
        let mut default = None;
        let type_switch = self.kind(at) == "TypeSwitch";
        let mut narrowed = vec![Value::default(); arms.len()];
        let mut tags = vec![BTreeSet::new(); arms.len()];
        let mut variants = switched
            .as_ref()
            .map(|v| v.fields.clone())
            .unwrap_or_default();
        if type_switch
            && !variants
                .keys()
                .any(|k| k.starts_with("<variant:") || k == "<nil-variant>")
        {
            self.gap(at, "type-switch subject has no finite tagged variant shape");
        }
        for (i, arm) in arms.iter().enumerate() {
            if arm.matches.is_empty() {
                default = Some(i);
                continue;
            }
            if type_switch {
                for operand in &arm.matches {
                    let typ = self.typ(*operand, frame);
                    let key = if self.r.native_builtin(*operand, "nil") {
                        "<nil-variant>".into()
                    } else {
                        variant_key(&typ)
                    };
                    if let Some(value) = variants.remove(&key) {
                        tags[i].insert(key.clone());
                        entries[i] = rest.clone();
                        if arm.matches.len() == 1 {
                            narrowed[i] = value
                        } else {
                            narrowed[i].fields.insert(key, value);
                        }
                    }
                }
                continue;
            }
            for operand in &arm.matches {
                let Some(mut tested) = rest.take() else { break };
                self.case_effect(&mut tested, frame, *operand, depth + 1);
                let known = self.case_known(subject, *operand, frame);
                if compile && known.is_none() {
                    self.gap(*operand, "compile-time switch match is not yet selected");
                }
                if known != Some(false) {
                    let mut yes = tested.clone();
                    if subject.is_some() || self.refine(&mut yes, *operand, true, frame) {
                        if let Some(entry) = &mut entries[i] {
                            entry.join(&yes)
                        } else {
                            entries[i] = Some(yes)
                        }
                    }
                }
                if known != Some(true)
                    && (subject.is_some() || self.refine(&mut tested, *operand, false, frame))
                {
                    rest = Some(tested);
                }
            }
        }
        if type_switch && variants.is_empty() {
            rest = None;
        }
        if let Some(i) = default {
            entries[i] = rest.take();
            if type_switch {
                tags[i].extend(variants.keys().cloned());
                narrowed[i].fields = variants;
            }
        }
        let mut falling: Option<State> = None;
        for (i, arm) in arms.iter().enumerate() {
            let mut entry = entries[i].take();
            if let Some(fall) = falling.take() {
                if let Some(entry) = &mut entry {
                    entry.join(&fall)
                } else {
                    entry = Some(fall)
                }
            }
            let Some(mut entry) = entry else { continue };
            if type_switch {
                // An opaque callback returns one tagged variant. Owners specific
                // to other tags were never allocated on this path. A conditional
                // alias cannot establish which tag its original owner returned.
                if let Some(subject) = &switched {
                    for (tag, field) in &subject.fields {
                        if tags[i].contains(tag) { continue; }
                        let mut inactive = BTreeSet::new();
                        field.owned_origins(&mut inactive, true);
                        for owner in inactive {
                            if matches!(&owner, Origin::Opaque(_, _, path) if path.contains(tag)) {
                                entry.life.insert(owner, ABSENT);
                            }
                        }
                    }
                }
                for name in self.group(at, "names") {
                    if self.kind(name) == "Unary" {
                        let source = subject.filter(|expr| self.kind(*expr)=="Ident");
                        let union = source.map(|expr| self.typ(expr,frame));
                        if !union.is_some_and(|typ| matches!(typ.storage_shape(), Type::Union(..)) &&
                            self.r.union_variants(&typ).iter().all(|t| matches!(t.storage_shape(), Type::Scalar{..} | Type::Enum(_)) && !self.reference_type(t,0)))
                            || arm.matches.len()!=1 {
                            self.gap(name, "a reference type-switch arm needs stable inline variant storage; storage borrowed from an input must remain read-only");
                        } else {
                            let address = self.local_address(&mut entry, source.unwrap(), name);
                            let key = variant_key(&self.typ(arm.matches[0], frame));
                            let locations = self.locations(&address).into_iter().map(|mut l| {l.path.push(key.clone()); l}).collect();
                            entry.aliases.insert(self.symbol(name),locations);
                        }
                    }
                    entry.env.insert(self.symbol(name), narrowed[i].clone());
                }
            }
            let exits = if arm.expression {
                let values = if self.kind(arm.body) == "SwitchResults" {
                    self.group(arm.body, "args")
                        .into_iter()
                        .flat_map(|expr| self.values(&mut entry, frame, expr, depth + 1))
                        .collect()
                } else {
                    self.values(&mut entry, frame, arm.body, depth + 1)
                };
                vec![Exit {
                    control: if entry.stopped {
                        Control::Stop
                    } else {
                        Control::Return
                    },
                    state: entry,
                    values,
                    at: arm.body,
                }]
            } else if compile {
                let statements = self.group(arm.body, "body");
                let mut exits = vec![Exit {
                    state: entry,
                    control: Control::Next,
                    values: vec![],
                    at: arm.body,
                }];
                for (i, statement) in statements.iter().enumerate() {
                    let mut next = vec![];
                    for exit in exits {
                        if exit.control != Control::Next {
                            next.push(exit)
                        } else {
                            next.extend(self.statement(
                                exit.state,
                                frame,
                                *statement,
                                tail && i + 1 == statements.len(),
                                depth + 1,
                            ))
                        }
                    }
                    exits = flow::join_results(next, &frame.result_names);
                }
                exits
            } else {
                self.statement(entry, frame, arm.body, tail, depth + 1)
            };
            for mut exit in exits {
                match exit.control {
                    Control::Fallthrough => {
                        if let Some(fall) = &mut falling {
                            fall.join(&exit.state)
                        } else {
                            falling = Some(exit.state)
                        }
                    }
                    Control::Break(target) if target == at => {
                        exit.control = Control::Next;
                        outward.push(exit)
                    }
                    _ => outward.push(exit),
                }
            }
        }
        if let Some(state) = rest {
            outward.push(Exit {
                state,
                control: Control::Next,
                values: vec![],
                at,
            });
        }
        if falling.is_some() {
            self.gap(at, "fallthrough has no following switch arm");
        }
        flow::join_results(outward, &frame.result_names)
    }

    pub(super) fn switch_values(
        &mut self,
        state: &mut State,
        frame: &mut Frame,
        at: Ref,
        depth: usize,
    ) -> Vec<Value> {
        let exits = self.switch(state.clone(), frame, at, true, depth + 1);
        let mut values: Vec<Value> = vec![];
        let mut merged: Option<State> = None;
        for exit in exits {
            if exit.control == Control::Stop {
                continue;
            }
            values.resize(values.len().max(exit.values.len()), Value::default());
            for (to, from) in values.iter_mut().zip(&exit.values) {
                if let Some(previous) = &merged {
                    to.join_alternatives(from, &previous.life, &exit.state.life);
                } else { *to = from.clone(); }
            }
            if let Some(merged) = &mut merged {
                merged.join(&exit.state)
            } else {
                merged = Some(exit.state)
            }
        }
        if let Some(merged) = merged {
            *state = merged
        } else {
            state.stopped = true;
        }
        values
    }
}
