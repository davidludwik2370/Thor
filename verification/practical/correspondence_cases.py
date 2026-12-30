"""Stage 7 inputs. Nothing here reads a Thor result, report, AST or cache entry."""
from dataclasses import dataclass, replace

from tests.test_practical_ownership import ACCESS, CONTINUE, REPLACE
from tools.translation_gate import digest, fingerprint, require
from . import disagreements, ownership_grid
from .disagreements import replaced

# A single configuration selects one arm at runtime. Both arms of choose
# still have to pass fn checking even if this caller only takes one of them.
CHOOSE = replaced(CONTINUE,
    'main :: proc() { fmt.println(choose(true,first), choose(false,first)) }',
    '''LEFT :: #config(LEFT, true)
main :: proc() { fmt.println(#runtime choose(LEFT,first)) }''')

# Marker operations are ordinary effects. They survive assertion elision.
ORDER = """package main
import "core:fmt"
Reader :: fn([]int) -> int
first :: fn(v: []int) -> int { v[0] }
take :: fn(v: []int, read: Reader) -> int { read(v) }
main :: proc() {
    a := make([]int, 2)
    defer fmt.println("leave")
    defer { delete(a); fmt.println("released") }
    defer fmt.println("unwind")
    a[1] = 7
    fmt.println(take(a[1:], first))
}
"""

NESTED = """package main
import "core:fmt"
import "core:slice"
import pure "thor:pure"
INPUT :: []int{3, 5}
Box :: struct { rows: [dynamic][]int }
make_box :: fn(input: []int) -> Box {
    rows: [dynamic][]int
    owned := slice.clone(input)
    append(&rows, owned, owned)
    return {rows}
}
main :: proc() {
    a := #run make_box(INPUT)
    b := #run make_box(INPUT)
    defer pure.destroy(a)
    defer pure.destroy(b)
    a.rows[0][0] = 42
    b.rows[1][1] = 17
    fmt.println(a.rows[0], a.rows[1], b.rows[0], b.rows[1])
}
"""

# Offsets of both nested helper origins shift when the comment changes.
GUARD = """package main
import "core:fmt"
// π
index :: proc(i: int) -> int { fmt.println("index", i); return i }
main :: proc() {
    rows := [][]int{{2,3},{5,7}}
    fmt.println(rows[index(-1)][index(-2)])
}
"""

# A single site in a read-only argument is exercised before/after release.
STALE = replaced(ACCESS, '_ = first(view)\n    delete(a)', 'delete(a)\n    _ = first(view)')


@dataclass(frozen=True)
class Program:
    name: str
    source: str
    output: str = ''
    flags: tuple = ()
    sibling: str = ''
    parent: str = ''
    # First failure site and expected related spans, as exact source expressions.
    fault: tuple = ()
    # This program must have a feasible unsafe trace. Never execute it.
    witness: bool = False
    facts: tuple = ()

    def sources(self):
        result = {'main.thor': self.source.encode()}
        if self.sibling:
            result['lib.thor'] = self.sibling.encode()
        return result

    def request(self, target):
        return dict(sources={k: digest(v) for k, v in self.sources().items()},
                    flags=list(self.flags), target=target)

    def identity(self, target):
        return fingerprint(self.request(target))

    def expectation(self):
        return fingerprint([self.output, self.fault, self.witness, self.facts])


def original(case):
    fault = ()
    if case.error:
        require(case.name == 'query-outer-spread', 'unknown refusal')
        fault = ('', case.error, 'ti.result_type_of(..one(1))')
    return Program(case.name, case.source, case.expected, case.flags, case.sibling, fault=fault)


def pairs(base):
    # Each twin changes one source occurrence or one option. Identical printed
    # output is deliberate for the address, zip, spread, call and query twins.
    changes = {
        'inline-field-address': ('p.right[-1]', 'p.right[1]'),
        'row-spread': ('..row[-1:] for row', '..rows[i][-1:] for row,i'),
        'named-zip': ('y=b[:], x=col', 'x=col, y=b[:]'),
        'captured-call': ('', '--comptime=required'),
        'captured-run': ('outer(4)', 'outer(6)'),
        'query-parameter': ('ti.result_type_of(use(x,a,read))', 'int'),
    }
    for name, (before, after) in changes.items():
        p = base[name]
        twin = replace(p, name=name+'-control', parent=name)
        if before:
            twin = replace(twin, source=replaced(p.source, before, after))
        else:
            twin = replace(twin, flags=(after,))
        if name == 'captured-run':
            twin = replace(twin, output=f'{4+1} {4+6}\n')
        yield twin


def arms():
    for broken in ('', 'a', 'b', 'ab'):
        # Compare against the same set of concrete alternatives used for
        # the ownership grid. Test each corrupted arm even if never selected.
        paths = [ownership_grid.arm(k, True, k in broken) for k in 'ab']
        source = CHOOSE
        for k in broken:
            context = 'keep = '+k+'\n            view = '
            source = replaced(source, context+k, context+('b' if k == 'a' else 'a'))
        if not ownership_grid.readable(paths):
            # For the double fault either path could be reported first.
            sites = tuple('delete('+('b' if k == 'a' else 'a')+')' for k in broken)
            yield Program('expired-'+broken, source, parent='choose',
                          fault=('thor/fn-safety', 'released', 'read(view)', *sites))
            continue
        for i, (life, owner, view) in enumerate(paths):
            value = (7, 4)[owner]
            yield Program('choose-right' if i else 'choose', source, f'{value}\n',
                          ('-define:LEFT=false',) if i else (), parent='choose' if i else '',
                          facts=(life, owner, view, 'first'))


def nested(seed=3):
    # Four independent rows, two per result. The cloned payload starts
    # identical in all of them. Distinguish sharing within and across calls.
    rows = [[seed, 5] for _ in range(4)]
    rows[0][0], rows[3][1] = 42, 17
    return Program('nested' if seed == 3 else 'nested-change',
                   replaced(NESTED, '{3, 5}', f'{{{seed}, 5}}'),
                   ' '.join(map(str, rows))+'\n', parent='' if seed == 3 else 'nested',
                   facts=(seed, 5))


def additions():
    yield from arms()
    yield Program('order', ORDER, '7\nunwind\nreleased\nleave\n')
    yield Program('order-control', replaced(ORDER,
                  '    defer fmt.println("unwind")\n    a[1] = 7',
                  '    a[1] = 7\n    fmt.println("unwind")'),
                  'unwind\n7\nreleased\nleave\n', parent='order')
    yield Program('access', ACCESS)
    yield Program('stale', STALE, parent='access', witness=True)
    yield Program('replaced', REPLACE, '74\n')
    yield Program('unreleased', replaced(REPLACE, '    delete(saved)\n', ''), parent='replaced',
                  fault=('thor/fn-owner-cleanup', "named allocation 'a'", 'a'))
    yield nested()
    yield nested(8)
    for shifted in (False, True):
        yield Program('shifted' if shifted else 'guard',
                      replaced(GUARD, '// π', '// π\n// αβγ') if shifted else GUARD,
                      'index -1\nindex -2\n5\n', parent='guard' if shifted else '')


def programs():
    base = {c.name: original(c) for c in disagreements.catalog()}
    controls = list(pairs(base))
    all_cases = [*base.values(), *controls, *additions()]
    cases = {p.name: p for p in all_cases}
    require(len(base) == 42 and len(controls) == 6 and len(cases) == len(all_cases),
            'incomplete comparison catalog')
    require(len({p.identity('host') for p in all_cases}) == len(cases), 'duplicate request')
    return cases
