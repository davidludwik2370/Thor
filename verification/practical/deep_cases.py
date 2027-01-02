"""Small, deterministic programs crossing fn, vet, #run and package boundaries."""
from dataclasses import dataclass, replace
from itertools import product

from tools.translation_gate import require

# Routes are independent of layout. The second iteration of the outer loop
# always encounters the chosen branch, even at the two ends of the inner loop.
EXITS = ('continue', 'break', 'return')
ROUTES = tuple(product((False, True), EXITS))
FAULTS = ('missing', 'twice', 'expired')
AXES = tuple(product((False, True), repeat=4))


@dataclass(frozen=True)
class Case:
    array: bool
    repeated: bool
    double_first: bool
    split: bool
    k: int
    slot: int
    bias: int = 4

    def edited(self):
        return replace(self, bias=7)


def generate(seed):
    require(type(seed) is int and 0 <= seed < 2**32, 'expected unsigned seed')
    # Every 16 consecutive seeds cover the complete layout product. Shifting
    # the window changes the data and where the inner loop leaves early.
    return Case(*AXES[seed % len(AXES)], 2 + seed * 5 % 11, (seed // 4 + seed) % 3)


def predict(case, flip, exit_kind):
    """Solve the integer recurrence without executing the emitted loop.

    A repeated owner in a checked result becomes independent at each slot.
    Inside an iteration the two deferred operations compose to 2*x+d.
    An early return captures x after addition but before either deferred
    mutation and before the second outer cleanup.
    """
    require(exit_kind in EXITS and 0 <= case.slot < 3, 'unreachable branch')
    x = case.k + (case.bias if flip else 0) + 1
    y = x if case.repeated else x + 2
    d = 1 if case.double_first else 2

    def advance(value, other, n):
        return (2**n)*value + (2*other+d)*(2**n-1)

    x = advance(x, y, 3)
    y += 2
    if exit_kind == 'return':
        x = advance(x, y, case.slot) + y
    else:
        x = advance(x, y, case.slot+1 if exit_kind == 'break' else 3)
        y += 2
    require(0 <= y < 100 and x*100+y < 2**31, 'ambiguous output encoding')
    return x*100+y


def expected(case):
    return [f'{n} {n}' for n in (predict(case, *route) for route in ROUTES)]


def project(split, imports, main, lib):
    if split:
        return {'main.thor': 'package main\n'+imports+'import "tasks"\n'+main,
                'tasks/logic.thor': 'package tasks\n'+lib}
    return {'main.thor': 'package main\n'+imports+lib+main}


def functions(case, fault=None):
    """Invalid variants have no #run calls and never receive a run command."""
    require(fault is None or fault in FAULTS, 'unknown fn control')
    kind = '[2][]int' if case.array else 'struct { x, y: []int }'
    x, y = ('pair[0]', 'pair[1]') if case.array else ('pair.x', 'pair.y')
    peer = '' if case.repeated else '    b := make([]int, 1)\n    b[0] = k + 3\n'
    ops = ('+= 1', '*= 2') if case.double_first else ('*= 2', '+= 1')
    release = '' if fault == 'missing' else f'    defer delete({y})\n'
    if fault == 'twice':
        release += f'    defer delete({x})\n'
    expire = '                delete(v)\n' if fault == 'expired' else ''
    lib = f"""Duo :: {kind}
one :: fn(k: int) -> Duo {{
    a := make([]int, 1)
    a[0] = k + 1
{peer}    return Duo{{a, {'a' if case.repeated else 'b'}}}
}}
two :: fn(k: int) -> Duo {{ one(k + {case.bias}) }}
forward :: fn(k: $T, cb: fn(T) -> $R) -> R {{ cb(k) }}
work :: fn(k: int, flip: bool, stop: int) -> int {{
    f: fn(int) -> Duo = one
    if flip {{ f = two }}
    pair := forward(k, f)
    defer delete({x})
{release}    v := {x}
    for i in 0..<2 {{
        defer {{ {y}[0] += 2 }}
        for j in 0..<3 {{
            defer {{ v[0] {ops[0]} }}
            defer {{ v[0] {ops[1]} }}
            v[0] += {y}[0]
            if j == {case.slot} && i == 1 {{
                if stop == 0 {{ continue }}
                if stop == 1 {{ break }}
{expire}                return v[0]*100 + {y}[0]
            }}
        }}
    }}
    return v[0]*100 + {y}[0]
}}
"""
    constants, calls = [], []
    if not fault:
        target = 'tasks.work' if case.split else 'work'
        for i, (flip, stop) in enumerate(ROUTES):
            call = f'{target}({case.k}, {str(flip).lower()}, {EXITS.index(stop)})'
            constants.append(f'C{i} :: #run {call}')
            calls.append(f'    r{i} := #runtime {call}\n    fmt.println(C{i}, r{i})')
    main = '\n'.join([*constants, 'main :: proc() {', *calls, '}', ''])
    return project(case.split, '' if fault else 'import "core:fmt"\n', main, lib)


@dataclass(frozen=True)
class Caller:
    split: bool
    view: bool
    exit_kind: str
    slot: int
    rebind_first: bool

    @property
    def verdict(self):
        # Interpret the deferred actions from the state after delete(a).
        current = 'a'
        for op in reversed(self.actions()):
            if op == 'bind':
                current = 'b'
            elif current == 'a':
                return 'unsafe'
        return 'safe'

    def actions(self):
        return ('read', 'bind') if self.rebind_first else ('bind', 'read')


def callers():
    return tuple(Caller(*args) for args in product((False, True), (False, True),
                                                   EXITS, range(3), (True, False)))


def procedure(case):
    require(case.exit_kind in EXITS and 0 <= case.slot < 3, 'unreachable caller branch')
    view = '[:]' if case.view else ''
    ops = {'bind': f'v = b{view}', 'read': '_ = v[0]'}
    a, b = (ops[op] for op in case.actions())
    lib = f"""walk :: proc() {{
    a := make([]int, 1)
    b := make([]int, 1)
    defer delete(b)
    v := a{view}
    for i in 0..<2 {{
        for j in 0..<3 {{
            if i == 1 && j == {case.slot} {{
                delete(a)
                defer {{ {a} }}
                defer {{ {b} }}
                {case.exit_kind}
            }}
        }}
    }}
}}
"""
    call = 'tasks.walk' if case.split else 'walk'
    return project(case.split, '', f'main :: proc() {{ {call}() }}\n', lib)


def site(files, pattern, token, occurrence=0):
    matches = [(file, i, line.index(token)+1) for file, source in files.items()
               for i, line in enumerate(source.splitlines(), 1) if pattern in line]
    return list(matches[occurrence])
