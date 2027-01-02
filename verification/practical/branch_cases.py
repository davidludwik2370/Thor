"""Independent exit predictions, generated Thor inputs and ownership checks."""
from dataclasses import dataclass
from itertools import product

from .checks import require

# Indexed by 2*p + q. These are source-level truth tables. No control
# interpreter, emitted code, analyzer annotations or traversal order is used.
ROUTES = {
    'nested': '1120', 'early': '2100', 'switch': '2100', 'fall': '2100',
    'repeat': '2100', 'static': '2100', 'break': '1120', 'and': '1120',
    'or': '1020', 'loop': '1200', 'continue': '1200', 'named': '2100',
}


@dataclass(frozen=True)
class Trial:
    kind: str
    flip: bool
    deferred: bool
    # 0 good, 1–3 omit the cleanup of one arm, 4–6 also release the result.
    fault: int

    @property
    def name(self):
        return f'{self.kind}-{int(self.flip)}{int(self.deferred)}-{self.fault}'

    def owner(self, arm):
        return (arm & 1) ^ int(self.flip)

    def affected(self, arm):
        return self.fault in (arm + 1, arm + 4)

    def result(self):
        return ''.join(str(self.owner(int(arm)) + 2) for arm in ROUTES[self.kind])

    def row(self):
        # Capture leaf identity even when two arms return the same owner.
        return f'{ROUTES[self.kind]} {self.result()} {int(not self.fault)}'

    def source(self, name='pick'):
        def leaf(i):
            x = self.owner(i)
            keep, drop = 'ab'[x], 'ba'[x]
            cleanup = [drop]
            if self.affected(i):
                cleanup = [] if self.fault < 4 else [drop, keep]
            statements = [f'kept{i} := {keep}']
            statements += [('defer ' if self.deferred else '') + 'delete(' + v + ')' for v in cleanup]
            if self.kind == 'named':
                statements += [f'out = kept{i}', 'return']
            else:
                statements += [f'return kept{i}']
            return '; '.join(statements)

        x, y, z = [leaf(i) for i in range(3)]
        code = {
            'nested': f'if p {{ if q {{ {x} }} }} else {{ {y} }}\n{z}',
            'early': f'if p {{ {x} }}\nif q {{ {y} }}\n{z}',
            'switch': f'switch {{\ncase p: {x}\ncase q: {y}\ncase: {z}\n}}',
            'fall': f'switch {{\ncase p: fallthrough\ncase q: if p {{ {x} }}; {y}\ncase: {z}\n}}',
            'repeat': f'if p {{ if !p {{ return a }}; {x} }}\nif q {{ {y} }}\n{z}',
            'static': f'when false {{ return a }}\nif p {{ {x} }}\nif q {{ {y} }}\n{z}',
            'break': f'switch {{\ncase p: if q {{ {x} }}; break\ncase: {y}\n}}\n{z}',
            'and': f'if p && q {{ {x} }}\nif !p {{ {y} }}\n{z}',
            'or': f'if !p || q {{ if q {{ {x} }}; {y} }}\n{z}',
            'loop': f'for _ in 0..<1 {{ if p {{ {x} }}; if q {{ break }}; {y} }}\n{z}',
            'continue': f'outer: for _ in 0..<1 {{ if p {{ {x} }}; if q {{ continue outer }}; {y} }}\n{z}',
            'named': f'if p {{ {x} }}\nif q {{ {y} }}\n{z}',
        }[self.kind]
        typ = '(out: []int)' if self.kind == 'named' else '[]int'
        return (f'{name} :: fn(p, q: bool) -> {typ} {{\n'
                'a := make([]int, 2)\nb := make([]int, 3)\n' + code + '\n}\n')

    def program(self):
        args = ', '.join(str(b).lower() for b in (self.flip, self.deferred))
        return ('package main\n' + self.source() +
                'main :: proc() { x := pick(' + args + '); defer delete(x); _ = len(x) }\n')


def cases():
    for fault, deferred, flip, kind in product(range(7), (False, True), (False, True), ROUTES):
        yield Trial(kind, flip, deferred, fault)


def expected_rows():
    for i, item in enumerate(cases()):
        yield f'branch {i} {item.row()}'


def native_program():
    """Batch only the valid functions. Test every input with checks active even in release."""
    definitions, body = [], []
    for i, trial in enumerate(cases()):
        if trial.fault:
            continue
        name = f'pick_{i}'
        definitions.append(trial.source(name))
        for bits, size in enumerate(trial.result()):
            args = ', '.join(str(bool(bits & mask)).lower() for mask in (2, 1))
            body.append(f'{{ x := {name}({args}); n := len(x); delete(x); '
                        f'if n != {size} {{ panic("{trial.name}/{bits}") }} }}')
    return 'package main\n' + ''.join(definitions) + 'main :: proc() {\n' + '\n'.join(body) + '\n}\n'


@dataclass(frozen=True)
class Boundary:
    name: str
    body: str

    def program(self):
        split = self.name.startswith('propagate')
        out = '(value: int, ok: bool)' if split else '[]int'
        helper = 'probe :: fn(p: bool) -> (int, bool) { return 7, p }\n' if split else ''
        return ('package main\n' + helper + f'pick :: fn(p: bool) -> {out} {{\n'
                'a := make([]int, 1)\n' + self.body + '\n}\nmain :: proc() {}\n')


def boundaries():
    # Compiled only. The branch that stops cannot make its sibling exempt
    # from cleanup. or_return, in contrast, creates a second normal exit.
    yield Boundary('stop', 'if p { panic("bad") }; return a')
    yield Boundary('stop-deferred', 'if p { defer delete(a); panic("bad") }; return a')
    yield Boundary('stop-before', 'if p { delete(a); _ = a[0]; panic("bad") }; return a')
    yield Boundary('stop-lost', 'if p { panic("bad") }; return make([]int, 1)')
    yield Boundary('propagate', 'defer delete(a); v := probe(p) or_return; return v, true')
    yield Boundary('propagate-lost', 'v := probe(p) or_return; delete(a); return v, true')
