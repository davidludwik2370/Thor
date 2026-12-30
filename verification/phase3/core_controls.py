"""Check which changes the real Lean rule applications refuse.

Compile clean applications first. Each variation changes a single proposition,
never the proved theorem, its arguments or the production compiler. A failure
somewhere else in the file is not a successful observation.
"""
from dataclasses import dataclass
import re

from verification.part_c import check as base


@dataclass(frozen=True)
class Rule:
    module: str
    name: str
    scope: str
    args: str
    changes: tuple


RULES = (
    Rule('P3GeneralProductMachine', 'publishPair', 'namespace Handoff\n',
         'v x d n args p a b layout types sliceA sliceB mutableB one two choices left right '
         'borrowed owned source key member allows fromParent take owns base q h clock live current separate',
         (('wrong input', 'key ∈ choices', 'key ∉ choices', 'allows'),
          ('stale authority', '= some x.ticket)', '= some (x.ticket + 1))', 'owns'),
          ('same origin', 'allocation.base ≠', 'allocation.base =', 'separate'),
          ('old ticket retained', 'old.epoch = some x.ticket', 'old.epoch = some (x.ticket+1)', ''))),
    Rule('P3GeneralProductUnwind', 'savePairAndUnwind', '',
         '@savePairAndUnwind d a b s mid after x y xs ys left right objects raw p cleanup env '
         'first second writeA writeB material layout',
         (('parallel instead of sequenced store', 'ys mid =', 'ys s =', 'writeB'),
          ('publish swapped results', '[x,y].mapM', '[y,x].mapM', 'material'),
          ('cleanup from old frame', 'cleanAt cleanup env after', 'cleanAt cleanup env s', ''))),
    Rule('P3GeneralSourceQueryReading', 'nativeOperand',
         'namespace QueryPlacement\nopen ThorFrontParse (Tree)\nvariable {α : Type}\n',
         'plain single head bound actual arity decode cmd ctx left right form r store off keep next',
         (('outer spread', 'lookup "ellipsis" = none', 'lookup "ellipsis" ≠ none', 'single'),
          ('wrong arity', 'args.length == 1', 'args.length == 3', 'arity'),
          ('run skipped operand', '= some off', '= some keep', ''))),
)


def source(root, rule):
    text = base.read(root / (rule.module + '.lean')).decode()
    start = 'theorem ' + rule.name + ' '
    base.need(text.count(start) == 1, 'Review rule ' + rule.name)
    scope = text[text.index('namespace '):text.index('set_option autoImplicit false')]
    decl = text.split(start)[1].split(' := by\n', 1)[0]
    args = rule.args if rule.args.startswith('@') else rule.name + ' ' + rule.args
    return (f'import {rule.module}\n{scope}set_option autoImplicit false\n{rule.scope}'
            f'example {decl} := by\n  exact {args}\n')


def check(root, search):
    target = root / 'CoreApplication.lean'

    def elaborate(code):
        target.write_text(code)
        base.run(['lean', '-DwarningAsError=true', target.name], root, search)

    count = 0
    for rule in RULES:
        code = source(root, rule)
        elaborate(code)
        for name, old, new, arg in rule.changes:
            base.need(code.count(old) == 1, 'Review core variation ' + name)
            variant = code.replace(old, new)
            line = len(variant.splitlines())
            try:
                elaborate(variant)
            except ValueError as exc:
                msg = str(exc)
                match = re.search(r'CoreApplication\.lean:(\d+):\d+: error[^\n]*', msg)
                if not (match and int(match[1]) == line and 'type mismatch' in msg.lower()
                        and (not arg or re.search(r'\b' + arg + r'\b', msg))):
                    raise ValueError(f'Unrelated failure for {name}: {exc}') from exc
                count += 1
            else:
                raise ValueError(f'Accepted altered application: {name}')
    print(f'Lean checked {len(RULES)} applications and rejected {count} altered statements.', flush=True)
