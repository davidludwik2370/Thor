"""Independent Odin and equivalent Thor forms of the composition trees."""
from dataclasses import dataclass, replace
from itertools import product

from tools.translation_gate import require
from . import compositions as gen, odin_reference as odin


# Evaluate the two choices with ordinary Odin branches. Reduce the producer
# to a number before returning, with neither escaping owners nor contracts.
# In particular, do not compute or interpolate any expected output here.
NATIVE = odin.COMMON + '''
observe :: proc(produce: proc(bool) -> int, consume: proc(^Trace, bool, int) -> int, flag, accept: bool) {
    tracker: mem.Tracking_Allocator
    mem.tracking_allocator_init(&tracker, context.allocator)
    defer mem.tracking_allocator_destroy(&tracker)
    t: Trace
    digest, answer: int
    {
        context.allocator = mem.tracking_allocator(&tracker)
        digest = produce(flag)
        score := digest
        if !accept { score = -score }
        record(&t, score)
        answer = consume(&t, flag, score)
        if len(tracker.allocation_map) != 0 || len(tracker.bad_free_array) != 0 { panic("unexpected lifetime") }
    }
    fmt.printf("%d %d|", digest, answer)
    for event in t.data[:t.size] { fmt.printf("%d,", event) }
    fmt.println()
}
'''


def reference(cases):
    lines = [NATIVE]
    main = ['main :: proc() {']
    for case in cases:
        k = case.seed
        r = odin.Reference(k)
        r.emit(f'produce_{k} :: proc(flag: bool) -> int {{')
        for name, base in zip(('a', 'b'), case.bases, strict=True):
            r.emit(f'{name} := make_three({base})')
            r.emit(f'defer delete({name})')
        first = 0 if case.config['callback'] == 'first' else 2
        r.emit(f'sample := a[{first}]')
        r.emit(f'if flag {{ sample = a[{2-first}] }}')
        r.emit('if !flag {')
        for i, arm in enumerate(case.producer):
            if i:
                r.emit('} else {')
            mark = r.value(arm.mark)
            name = arm.owner
            r.emit(f'{name}[1] = {mark}')
            extra = ''
            if case.config['results'] == 'distinct':
                extra = ' + (31+1)*1000000'
            elif case.config['results'] == 'repeated':
                # Mutating the second promoted result cannot alter the first.
                extra = f' + ({name}[0]+1)*1000000'
            r.emit(f'return ({name}[0]*100 + {name}[1])*100 + {name}[2]{extra}')
        r.emit('}')
        r.emit('}')
        r.emit(f'consume_{k} :: proc(t: ^Trace, flag: bool, score: int) -> int {{')
        r.statements(case.observer)
        r.emit('}')
        lines.extend(r.lines)
        for flag, accept in product(('false','true'), repeat=2):
            main.append(f'observe(produce_{k},consume_{k},{flag},{accept})')
    return '\n'.join(lines + main + ['}', ''])


@dataclass(frozen=True)
class Form:
    specialized: bool
    direct: bool
    rewritten: bool

    @property
    def name(self):
        return '-'.join(('int' if self.specialized else 'generic',
                         'direct' if self.direct else 'callback',
                         'rewrite' if self.rewritten else 'original'))


FORMS = tuple(Form(*bits) for bits in product((False, True), repeat=3))


def rewrite(case):
    # Negating the test and swapping arms preserves which owner is available.
    # Keep the original bindings, expression trees and aliases untouched.
    cfg = case.config
    for axis in ('branch', 'exit', 'guard', 'test'):
        a, b = gen.AXES[axis]
        cfg[axis] = b if cfg[axis] == a else a
    return replace(case, factors=tuple(cfg.values()), caller=case.caller[::-1])


# Match the reader's polymorphic or concrete signature, keeping argument
# evaluation before the arithmetic branch (including effectful operands).
DIRECT_HELPERS = """first :: fn(xs: []int) -> int { xs[0] }
last :: fn(xs: []int) -> int { xs[-1] }
through :: fn(xs: []$T, use_last: bool) -> T { if use_last { return xs[-1] }; return xs[0] }
combine :: fn(test: bool, a, b: int) -> int { if test { return a+b }; return a-b }
"""


def header(form):
    calls = DIRECT_HELPERS if form.direct else gen.p.CALL_HELPERS
    if form.specialized:
        calls = calls.replace('$T', 'int').replace('[]T', '[]int').replace('-> T ', '-> int ')
    return gen.p.HEADER.replace(gen.p.CALL_HELPERS, calls)


def variant(cases, form):
    if form.rewritten:
        changed = tuple(map(rewrite, cases))
        for before, after in zip(cases, changed, strict=True):
            require(gen.observations(before) == gen.observations(after), f'bad rewrite {before.seed}')
        cases = changed
    return gen.source(cases, header=header(form), direct_calls=form.direct, compare_runtime=True)
