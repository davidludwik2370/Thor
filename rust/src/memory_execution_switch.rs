//! Ordered switch selection for the concrete entry-point proof. The subject
//! has already run when a case is tested. Never execute a skipped result.
use super::*;

impl Execution<'_, '_> {
    pub(super) fn matches_case(
        &mut self,
        tag: Value,
        at: Ref,
        frame: &Frame,
        depth: usize,
    ) -> Result<bool> {
        let tag = tag.comparison_operand();
        let node = self.s(at).node(at.node);
        if node.kind == "Binary" && matches!(node.op.as_str(), "..<" | "..=") {
            let inclusive = node.op == "..=";
            self.step(at, depth)?;
            let lo = self.field(at, "left")?;
            let hi = self.field(at, "right")?;
            // A range may lower to a short-circuit condition. Do not
            // unconditionally evaluate an effectful upper endpoint.
            if matches!(tag, Value::Int(_) | Value::UnknownInt)
                && self.simple_bound(lo)
                && self.simple_bound(hi)
            {
                let low = self.integer(lo, frame, depth + 1)?;
                let high = self.integer(hi, frame, depth + 1)?;
                if let Value::Int(n) = tag {
                    return Ok(n >= low && if inclusive { n <= high } else { n < high });
                }
                return self.unknown_case(at);
            }
            return Err(self.gap(
                at,
                "The switch range needs stable integer endpoints and a known subject.",
            ));
        }
        let (operand, op) = if node.kind == "CaseComparison" {
            self.step(at, depth)?;
            (
                self.field(at, "expr")?,
                self.r.sources[at.file].node(at.node).op.as_str(),
            )
        } else {
            (at, "==")
        };
        let value = self.expr(operand, frame, depth + usize::from(operand != at))?;
        match (tag, value.comparison_operand(), op) {
            (Value::Int(x), Value::Int(y), "==") => Ok(x == y),
            (Value::Int(x), Value::Int(y), "!=") => Ok(x != y),
            (Value::Int(x), Value::Int(y), "<") => Ok(x < y),
            (Value::Int(x), Value::Int(y), "<=") => Ok(x <= y),
            (Value::Int(x), Value::Int(y), ">") => Ok(x > y),
            (Value::Int(x), Value::Int(y), ">=") => Ok(x >= y),
            (Value::Bool(x), Value::Bool(y), "==") => Ok(x == y),
            (Value::Bool(x), Value::Bool(y), "!=") => Ok(x != y),
            (Value::Tag(x), Value::Tag(y), "==") => Ok(self.text(x) == self.text(y)),
            (
                Value::Int(_) | Value::UnknownInt,
                Value::Int(_) | Value::UnknownInt,
                "==" | "!=" | "<" | "<=" | ">" | ">=",
            )
            | (
                Value::Bool(_) | Value::UnknownBool,
                Value::Bool(_) | Value::UnknownBool,
                "==" | "!=",
            ) => self.unknown_case(at),
            _ => Err(self.gap(at, "The switch case needs a proven comparison.")),
        }
    }

    // Both continuations must be safe. A counterexample that depends on
    // a hypothetical match is not a witness of a reachable violation.
    fn unknown_case(&mut self, at: Ref) -> Result<bool> {
        self.feasibility_gap.get_or_insert_with(|| {
            Event::at(
                self.r,
                at,
                "Vet cannot establish whether this switch alternative is selected.",
            )
        });
        self.condition(Value::UnknownBool, at)
    }

    pub(super) fn switch_value(&mut self, at: Ref, frame: &Frame, depth: usize) -> Result<Value> {
        let src = &self.r.sources[at.file];
        let tag = match self.role(at, "selector") {
            Some(subject) => self.expr(subject, frame, depth)?,
            None => Value::Bool(true),
        };
        let r = self.r;
        let missing = || {
            Stop::Gap(Event::at(
                r,
                at,
                "The switch expression needs a complete set of case and result locations.",
            ))
        };
        let cases = src.node(at.node).data["cases"]
            .as_array()
            .ok_or_else(missing)?;
        let reference = |v: &serde_json::Value| {
            crate::ast::Span::from_wire(v)
                .and_then(|span| src.at(span, at.node))
                .map(|node| Ref { node, ..at })
        };
        let mut default = None;
        for case in cases {
            let result = reference(&case["result"]).ok_or_else(missing)?;
            self.step(result, depth)?;
            let alternatives = case["matches"].as_array().ok_or_else(missing)?;
            if alternatives.is_empty() {
                default = Some(result);
            }
            for operand in alternatives {
                let cond = reference(operand).ok_or_else(missing)?;
                if self.matches_case(tag, cond, frame, depth)? {
                    return self.expr(result, frame, depth);
                }
            }
        }
        let result = default
            .ok_or_else(|| self.gap(at, "No switch result was established for this subject."))?;
        self.expr(result, frame, depth)
    }
}
