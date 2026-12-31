"""Frozen single edits for the hardening campaign. Applied only to disposable Rust copies."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Edit:
    name: str
    area: str
    file: str
    old: str
    new: str


TRIALS = (
    Edit("exclude-first", "lowering", "switches.rs",
         'self.g(") >= (", operand)', 'self.g(") > (", operand)'),
    Edit("reverse-parts", "lowering", "concatenation.rs",
         'in values.into_iter().enumerate()', 'in values.into_iter().rev().enumerate()'),
    Edit("wrong-extremum", "lowering", "extrema.rs",
         '"{module}.{name}_{}("', '"{module}.min_{}("'),
    Edit("lose-plus", "omission", "formatting.rs",
         "self.flags.contains('+')", 'false'),
    Edit("lose-filter", "omission", "comprehensions.rs",
         'this.g("if ",id),condition,this.g(" {', 'this.g("if true || ",id),condition,this.g(" {'),
    Edit("lose-argument-text", "omission", "sourceidentity.rs",
         'source_expression(self.source, *arg)', 'String::new()'),
    Edit("first-output-type", "type", "resultlower.rs",
         'self.g(format!(",{index})"), id)', 'self.g(format!(",{index}*0)"), id)'),
    Edit("index-width", "type", "typedloops.rs",
         '                target,\n                self.g(\n                    format!(",{})',
         '                self.g("u32", annotation),\n                self.g(\n                    format!(",{})'),
    Edit("range-width", "type", "typedloops.rs",
         'target.clone(),\n                        self.g(", ", bound)',
         'self.g("i32", bound),\n                        self.g(", ", bound)'),
    Edit("first-owner-only", "cleanup", "scopedlower.rs",
         'for name in names {\n            let allocator', 'for name in names.into_iter().take(1) {\n            let allocator'),
    Edit("omit-temporary-cleanup", "cleanup", "lower.rs",
         r'format!("defer {module}.destroy({pointer})\n")', r'format!("_ = {pointer}\n")'),
    Edit("forward-exit", "cleanup", "memory_execution.rs",
         'for action in pending.into_iter().rev()', 'for action in pending'),
)

# The comment changes no tokens. The other control deliberately fails rustc
# before a single compiler observation can be made.
CONTROLS = (
    Edit("comment-only", "control", "formatting.rs",
         'let align = if self.flags', 'let align = /* horizontal */ if self.flags'),
    Edit("bad-rust-type", "control", "formatting.rs",
         'let align = if self.flags.contains', 'let _: u8 = false; let align = if self.flags.contains'),
)

# Fixed before measuring the initial panel. Only their first run against
# the frozen expanded panel is a holdout measurement.
RESERVED = (
    Edit("exclude-last", "lowering", "switches.rs",
         'if node.op == "..=" { ") <= (" }', 'if node.op == "..=" { ") < (" }'),
    Edit("discard-literal", "omission", "lower.rs",
         r'buffer_write_string(&{builder}, {literal})\n', r'buffer_write_string(&{builder}, {literal}[:0])\n'),
    Edit("collected-width", "type", "comprehensions.rs",
         'let typ=if let Some(annotation)=value_type{this.render(annotation,None,true)?}',
         'let typ=if let Some(annotation)=value_type{this.g("i32",annotation)}'),
    Edit("forward-contract-exit", "cleanup", "memory_ownership.rs",
         'deferred[..active].iter().rev()', 'deferred[..active].iter()'),
    Edit("wrong-alignment", "lowering", "formatting.rs",
         '"Left"\n        } else {', '"Right"\n        } else {'),
    Edit("omit-zero-padding", "omission", "formatting.rs",
         "self.flags.contains('0')", 'false'),
)
