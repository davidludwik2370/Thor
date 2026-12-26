"""Propose a derivation for the closed grammar in ThorProgram.lean.

Read Thor independently of the compiler AST. Pass both entire observed
token lists to Lean. A guessed plan can fail to match but cannot waive a check.
"""
from dataclasses import dataclass
import json
import re

if __package__:
    from .translation_interfaces import check_ledger
    from .program_accounting import ledger, scan
    from .translation_sites import Outside, REL, require
else:
    from translation_interfaces import check_ledger
    from program_accounting import ledger, scan
    from translation_sites import Outside, REL, require


class Cursor:
    def __init__(self, words):
        self.words = words
        self.i = 0

    @property
    def next(self):
        return self.words[self.i].text if self.i < len(self.words) else None

    @property
    def pos(self):
        return self.words[self.i].start if self.i < len(self.words) else (
            self.words[-1].end if self.words else 0)

    def fail(self, what):
        word = self.next or '<end>'
        raise Outside(f'source byte {self.pos}, expected {what}, found {word[:40]!r}')

    def take(self, *items):
        for item in items:
            if self.next != item:
                self.fail(item)
            self.i += 1

    def name(self):
        x = self.next or ''
        if not re.fullmatch(r'[A-Za-z_]\w*', x) or x.startswith('__') or x in {
                '_', 'main', 'fmt', 'assert', 'int', 'type_of', 'context', 'fn', 'proc',
                'return', 'true', 'false', 'case', 'switch', 'defer', 'import', 'package', 'typeid'}:
            self.fail('fresh user identifier')
        self.take(x)
        return x

    def number(self):
        negative = self.next == '-'
        if negative:
            self.take('-')
        n = self.next or ''
        if not re.fullmatch(r'0|[1-9][0-9]{0,9}', n) or int(n) >= 2**31 or (negative and n == '0'):
            self.fail('portable decimal integer')
        self.take(n)
        return '-' + n if negative else n


def quote(s):
    require(s.isprintable(), 'non-printable token')
    return json.dumps(s, ensure_ascii=False)


def propose(words):
    c = Cursor(words)
    c.take('package', 'main', ';')
    printing = c.next == 'import'
    if printing:
        c.take('import', '"core:fmt"', ';')
    name = c.name()
    c.take('::')
    start = c.pos
    c.take('fn', '(')
    arg = c.name()
    c.take(':', 'int', ')', '->', 'int', '{')
    switch = c.pos
    c.take('switch', arg, '{')
    arms = []
    while True:
        c.take('case')
        op = c.next
        if op == ':':
            c.take(':')
            default = c.number()
            c.take(';', '}')
            end = words[c.i-1].end
            break
        if op not in REL or op == '==':
            c.fail('comparison guard')
        c.take(op)
        bound = c.number()
        c.take(':')
        value = c.number()
        c.take(';')
        arms.append(f'(.mk .{REL[op]} ({bound}) ({value}))')
    require(arms, 'expected at least one comparison case')
    c.take(';', '}', ';', 'main', '::', 'proc', '(', ')', '{')
    local = None
    names = [name, arg]
    if c.i+2 < len(words) and words[c.i+1].text == ':=' and words[c.i+2].text != name:
        local = c.name()
        names.append(local)
        c.take(':=')
        actual = c.number()
        c.take(';')
    if printing:
        c.take('fmt', '.', 'println', '(')
    else:
        result = c.name()
        names.append(result)
        c.take(':=')
    c.take(name, '(')
    if local:
        c.take(local)
    else:
        actual = c.number()
    c.take(')')
    if printing:
        c.take(')', ';')
        out = '.print'
    else:
        c.take(';', 'assert', '(', result, '==')
        out = f'(.assertion {quote(result)} ({c.number()}))'
        c.take(')', ';')
    c.take('}', ';')
    if c.next is not None:
        c.fail('end of the program')
    require(len(set(names)) == len(names), 'expected distinct declaration names')
    local_term = f'(some {quote(local)})' if local else 'none'
    plan = (f'.mk {quote(name)} {quote(arg)} (.mk [{",".join(arms)}] ({default})) '
            f'({actual}) {local_term} {out}')
    return plan, f'.mk {start} {switch} {end}'


PREAMBLE = '''import ThorProgram
open ThorProgram ThorAccounting ThorSemantics
set_option maxRecDepth 4096
'''


@dataclass(frozen=True)
class Program:
    plan: str
    loc: str
    mode: str
    source: list
    target: list

    @classmethod
    def read(cls, unit):
        require(unit.mode in ('normal', 'required', 'aggressive', 'override'), 'unknown mode')
        words = scan(unit.raw)
        plan, loc = propose(words)
        return cls(plan, loc, unit.mode, words, scan(unit.odin, target=True))

    def declarations(self):
        return (f'def proposed : UnitPlan := {self.plan}\n'
                f'def positions : Locations := {self.loc}\n'
                f'def policy : Mode := .{self.mode}\n')

    def description(self):
        return (self.declarations() +
                '#eval describe "source" (thor proposed)\n'
                '#eval describe "target" (odin proposed policy positions)\n')

    def account(self, description):
        return {side: ledger(description, side, words)
                for side, words in [('source', self.source), ('target', self.target)]}

    def proof(self, *, negative=False):
        def stream(words):
            return '[' + ','.join(quote(w.text) for w in words) + ']'
        facts = (self.declarations() + f'def src := {stream(self.source)}\n'
                 f'def dst := {stream(self.target)}\n')
        if negative:
            return facts + 'example : ¬ Accepted src dst proposed policy positions := by decide +kernel\n'
        return facts + ('example : Verified src dst policy :=\n'
                        '  certify proposed positions (by decide +kernel)\n')


def verify_program(unit, kernel, models):
    p = Program.read(unit)
    with kernel(models) as (lean, script):
        script.write_text(PREAMBLE + p.description(), encoding='utf-8')
        account = p.account(lean(str(script)))
        checks = check_ledger('thor proposed', p.source, account['source'], quote)
        checks += check_ledger('odin proposed policy positions', p.target, account['target'], quote)
        script.write_text('import ThorInterfaces\n' + PREAMBLE + p.proof() + checks, encoding='utf-8')
        lean(str(script))
    return account


def preflight(path):
    """Reject projects outside the grammar before running their compiler."""
    if path.is_dir():
        files = sorted(p for p in path.iterdir() if p.suffix in ('.thor', '.odin'))
        require(len(files) == 1, f'expected a single source file, found {len(files)}')
        path = files[0]
    require(path.suffix == '.thor' and path.is_file(), 'expected a Thor program')
    propose(scan(path.read_bytes().decode()))
    return path
