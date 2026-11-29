"""Finite conformance checks for order, multiplicity and skipped expressions."""
import itertools
import os
import subprocess
import unittest

from tests import test_rust_compiler as native


# A trace records the site, not just the number of calls. Keep all writes local
# so the same instrumentation can run inside an explicit compile-time request.
PRELUDE = '''package main
import "core:fmt"
Log :: struct { sites: [24]u8, n: int }
mark :: proc(log: ^Log, site, value: int) -> int {
    if log.n >= len(log.sites) { panic("trace overflow") }
    log.sites[log.n] = u8(site)
    log.n += 1
    return value
}
optional :: proc(value: int, ok: bool) -> (int, bool) { return value, ok }
digest :: proc(s: string) -> int {
    h := 0
    for c in s { h = (11*h + int(c)) % 97 }
    return h
}
sum_owned :: proc(values: []int) -> int {
    defer delete(values)
    total := 0
    for value in values { total += value }
    return total
}
Callback :: proc(log: ^Log, a, b: int) -> int
plus :: proc(log: ^Log, a, b: int) -> int { return mark(log, 91, a+b) }
minus :: proc(log: ^Log, a, b: int) -> int { return mark(log, 92, a-b) }
pick :: proc(choice: int) -> Callback {
    if choice == 1 { return minus }
    return plus
}
report :: proc(value: int, log: Log) {
    fmt.print(value, "|", sep="")
    for i in 0..<log.n { fmt.print(log.sites[i], ",", sep="") }
    fmt.println()
}
'''

KINDS = ('switch', 'fallback', 'format', 'collect', 'callback', 'ternary', 'array')
STATES = range(3)


def expression(kinds, value='5', depth=0, *, pure_callback=False):
    """Nest the actual language constructs inline so their helpers interact."""
    if not kinds:
        return f'mark(log, 80, {value})'
    kind, *rest = kinds
    def child(arg):
        return expression(rest, arg, depth + 1, pure_callback=pure_callback)
    def mark(slot, arg):
        return f'mark(log, {10 * (depth + 1) + slot}, {arg})'
    state = ('a', 'b')[depth]
    if kind == 'switch':
        return (f'(switch {mark(0, state)} {{ case < {mark(1, 1)}: {child(value)}; '
                f'case < {mark(2, 2)}: {mark(3, 7)}; case: {mark(4, 9)} }})')
    if kind == 'fallback':
        return f'(optional({mark(0, 7)}, {state} == 1) or_else {child(value)})'
    if kind == 'ternary':
        return f'({mark(0, state)} == 1 ? {child(value)} : {mark(1, 4)})'
    if kind == 'array':
        elements = ', '.join((mark(0, 2), child(value), mark(1, 4)))
        return f'([{elements}])[{mark(2, state + " - 3")}]'
    if kind == 'format':
        return ('digest(f"{' + child(value) + ':{' + mark(0, state + ' + 1')
                + '}}/{' + mark(1, 6) + '}")')
    if kind == 'collect':
        item = f'item_{depth}'
        return (f'sum_owned([{child(item)} for {item} in {mark(0, 0)}..<{mark(1, state + " + 1")} '
                f'if {mark(2, item)} != 1])')
    if kind == 'callback':
        if pure_callback:
            return f'pick_fn({mark(0, state)})({child(value)}, {mark(1, 3)})'
        return f'pick({mark(0, state)})(log, {child(value)}, {mark(1, 3)})'
    raise ValueError(kind)


def reference(kinds, states, trace, value=5, depth=0, *, pure_callback=False):
    """Execute the rule against ordinary Python values without reading compiler output."""
    if not kinds:
        trace.append(80)
        return value
    kind, *rest = kinds
    base = 10 * (depth + 1)
    state = states[depth]
    def child(arg):
        return reference(rest, states, trace, arg, depth + 1, pure_callback=pure_callback)
    if kind == 'switch':
        trace.extend((base, base + 1))
        if state == 0:
            return child(value)
        trace.extend((base + 2, base + (3 if state == 1 else 4)))
        return 7 if state == 1 else 9
    if kind == 'fallback':
        trace.append(base)
        return 7 if state == 1 else child(value)
    if kind == 'ternary':
        trace.append(base)
        if state == 1:
            return child(value)
        trace.append(base + 1)
        return 4
    if kind == 'array':
        trace.append(base)
        middle = child(value)
        trace.extend((base + 1, base + 2))
        return (2, middle, 4)[state]
    if kind == 'format':
        number = child(value)
        trace.extend((base, base + 1))
        text = f'{number:>{state + 1}}/6'
        h = 0
        for c in text:
            h = (11 * h + ord(c)) % 97
        return h
    if kind == 'collect':
        trace.extend((base, base + 1))
        total = 0
        for item in range(state + 1):
            trace.append(base + 2)
            if item != 1:
                total += child(item)
        return total
    if kind == 'callback':
        trace.append(base)
        operand = child(value)
        trace.append(base + 1)
        if not pure_callback:
            trace.append(92 if state == 1 else 91)
        return operand - 3 if state == 1 else operand + 3
    raise ValueError(kind)


def line(value, trace):
    return f'{value}|' + ''.join(f'{site},' for site in trace)


def shapes():
    for outer, inner in itertools.product(KINDS, repeat=2):
        if outer == inner == 'collect':
            continue  # Direct syntactic nesting is explicitly rejected.
        yield outer, inner


class EvaluationOrderTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def verify(self, source, expected, flags):
        self.source.write_text(source, encoding='utf-8')
        run = self.invoke('rust', flags=flags)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        lines = run.stdout.splitlines()
        self.assertEqual(len(lines), len(expected), run.stdout)
        for actual, (case, wanted) in zip(lines, expected):
            self.assertEqual(actual, wanted, f'{case} with {flags}')

    def test_nested_runtime_expressions(self):
        procedures, calls, expected = [], [], []
        for kinds in shapes():
            name = '_'.join(kinds) + '_case'
            procedures.append(f'{name} :: proc(log: ^Log, a, b: int) -> int {{ return {expression(kinds)} }}')
            calls.append(f'for a in 0..<3 {{ for b in 0..<3 {{ log: Log; v := {name}(&log, a, b); report(v, log) }} }}')
            for states in itertools.product(STATES, repeat=2):
                trace = []
                value = reference(kinds, states, trace)
                expected.append(((kinds, states), line(value, trace)))
        source = PRELUDE + '\n'.join(procedures + ['main :: proc() {', *calls, '}\n'])
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(source, expected, flags)

    def test_compile_time_expressions_return_their_traces(self):
        # The helpers operate on the caller's local trace. A pure selected
        # callback returns a distinguishable value without writing to the log.
        code = [PRELUDE, """
Pure :: fn(a, b: int) -> int
add :: fn(a, b: int) -> int { a+b }
subtract :: fn(a, b: int) -> int { a-b }
pick_fn :: fn(choice: int) -> Pure { if choice == 1 { return subtract }; return add }
Sample :: struct { value: int, trace: Log }
"""]
        body, expected = [], []
        for kinds in shapes():
            name = '_'.join(kinds) + '_case'
            expr = expression(kinds, pure_callback=True)
            code.append(f'{name} :: proc(log: ^Log, a, b: int) -> int {{ return {expr} }}')
            body.append(f'for a in 0..<3 {{ for b in 0..<3 {{ values[i].value = {name}(&values[i].trace, a, b); i += 1 }} }}')
            for states in itertools.product(STATES, repeat=2):
                trace = []
                value = reference(kinds, states, trace, pure_callback=True)
                expected.append(((kinds, states), line(value, trace)))
        code.extend([f'Samples :: [{len(expected)}]Sample', 'batch :: proc() -> Samples { values: Samples; i := 0',
                     *body, 'return values }', 'RESULT :: #run batch()',
                     'main :: proc() { for s in RESULT { report(s.value, s.trace) } }'])
        source = '\n'.join(code) + '\n'
        for flags in (['--comptime=required'], ['--comptime=override', *native.UNCHECKED]):
            with self.subTest(flags=flags):
                self.verify(source, expected, flags)

    def test_computed_ordinary_callback_in_required_evaluation(self):
        # An ordinary returned proc can have effects that its signature hides.
        self.source.write_text(PRELUDE + '''
work :: proc() -> int { log: Log; return pick(0)(&log, 5, 3) }
RESULT :: #run work()
main :: proc() { fmt.println(RESULT) }
''')
        run = self.invoke('rust', 'check')
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn('computed proc value', run.stderr)

    def test_result_type_queries_validate_computed_calls_without_running_them(self):
        source = PRELUDE.replace('import "core:fmt"', 'import "core:fmt"\nimport ti "thor:intrinsics"') + """
Pair :: proc(n: int) -> (x, y: int)
Scalar :: proc(n: int) -> int
log: Log
pair :: proc(n: int) -> (x, y: int) { return mark(&log, 3, n), n+1 }
get :: proc() -> Pair { _ = mark(&log, 1, 0); return pair }
scalar :: proc(n: int) -> int { return mark(&log, 3, n) }
main :: proc() {
    pair_value: ti.result_type_of(get()(mark(&log, 2, 9)))
    callbacks := [Scalar(scalar)]
    scalar_value: ti.result_type_of(callbacks[mark(&log, 4, 0)](mark(&log, 5, 9)))
    pair_value = {x=3, y=7}
    scalar_value = 1
    report(10*pair_value.x + pair_value.y + scalar_value, log)
}
"""
        for flags in ([], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(source, [('unevaluated', line(38, []))], flags)
        for argument in ('mark(&log, 2, 9)', 'mark(&log, 5, 9)'):
            with self.subTest(argument=argument):
                self.source.write_text(source.replace(argument, '"wrong"'), encoding='utf-8')
                run = self.invoke('rust', 'check')
                self.assertEqual(run.returncode, 1, run.stderr)
                self.assertIn('wrong', run.stderr)

    def test_multi_result_discard_masks_and_lazy_switch(self):
        code = [PRELUDE, """
read :: proc(log: ^Log, ok: bool) -> (int, int, int, bool) {
    _ = mark(log, 2, 0)
    return 7, 8, 9, ok
}
main :: proc() {
"""]
        expected = []
        for mask in range(8):
            names = ['x', 'y', 'z']
            slots = [bool(mask & (1 << i)) for i in range(3)]
            lhs = ', '.join(n if keep else '_' for n, keep in zip(names, slots))
            rhs = ', '.join(f'mark(&log, {3+i}, {i+1})' if keep else '_'
                            for i, keep in enumerate(slots))
            code.append(f'''for state in 0..<3 {{
    log: Log
    x, y, z := 0, 0, 0
    {lhs} = switch mark(&log, 1, state) {{
        case < 2: read(&log, state == 1) or_else ({rhs})
        case: break
    }}
    report(100*x + 10*y + z, log)
}}''')
            for state in STATES:
                trace = [1] if state == 2 else [1, 2]
                if state == 0:
                    trace += [3+i for i in range(3) if slots[i]]
                digits = ((1, 2, 3), (7, 8, 9), (0, 0, 0))[state]
                value = sum(mult*n for mult, n, keep in zip((100, 10, 1), digits, slots) if keep)
                expected.append(((mask, state), line(value, trace)))
        source = '\n'.join(code) + '\n}\n'
        for flags in ([], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(source, expected, flags)

    def test_membership_visits_needle_before_container(self):
        # Container getters borrow the supplied storage. The trace distinguishes
        # the direct set lowering from the generic, temporary and native paths.
        code = [PRELUDE, """
tap :: proc(log: ^Log, x: $T) -> T { _ = mark(log, 2, 0); return x }
borrow_set :: proc(log: ^Log, s: set[int]) -> set[int] { _ = mark(log, 2, 0); return s }
main :: proc() {
s := set[int]{3}
defer delete(s)
m := make(map[int]int)
defer delete(m)
m[3] = 1
"""]
        cases = [('borrow_set(&log, s)', [1, 2]), ('tap(&log, s)', [1, 2]),
                 ('set[int]{mark(&log, 2, 3)}', [1, 2]), ('tap(&log, m)', [1, 2]),
                 ('[mark(&log, 2, 3), mark(&log, 3, 3)]', [1, 2, 3]),
                 ('mark(&log, 2, 3)..<mark(&log, 3, 4)', [1, 2, 3])]
        expected = []
        for container, trace in cases:
            for needle, op in itertools.product((2, 3), ('in', 'not_in')):
                code.append(f'{{ log: Log; found := mark(&log, 1, {needle}) {op} {container}; report(int(found), log) }}')
                expected.append(((container, needle, op), line(int((needle == 3) == (op == 'in')), trace)))
        source = '\n'.join(code) + '\n}\n'
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(source, expected, flags)

    def test_array_sources_match_native_iteration(self):
        prefix = PRELUDE + """
visit :: proc(log: ^Log, backing: ^[3]int, i, v: int) -> int {
    if i < 2 { backing[i+1] = 20+i }
    return mark(log, v, v)
}
snapshot :: proc(log: ^Log, a: [3]int) -> [3]int { _ = mark(log, 1, 0); return a }
"""
        programs = {kind: [] for kind in ('odin', 'plain', 'typed', 'comprehension')}
        expected = []

        def body(iterable, storage, kind):
            visit = f'visit(log, {storage}, int(i), v)'
            if kind == 'comprehension':
                return f'return sum_owned([{visit} for v, (i:u8) in {iterable}])'
            index = '(i:u8)' if kind == 'typed' else 'i'
            return f'total := 0; for v, {index} in {iterable} {{ total += {visit} }}; return total'

        for name, iterable, storage, generic, snapshot in (
            ('field', 'p^[0]', '&p^[0]', False, False),
            ('generic_field', 'p^[0]', '&p^[0]', True, False),
            ('indexed', 'p^[mark(log, 1, 0)]', '&p^[0]', False, False),
            ('generic_indexed', 'p^[mark(log, 1, 0)]', '&p^[0]', True, False),
            ('generic_map_row', 'p^[mark(log, 1, 0)]', '&p^[0]', True, False),
            ('temporary', 'snapshot(log, p^[0])', '&p^[0]', False, True),
        ):
            header = f'{name} :: proc(log: ^Log, p: ^' + ('$T' if generic else '[1][3]int') + ') -> int { '
            for kind, program in programs.items():
                program.append(header + body(iterable, storage, kind) + ' }')
            trace = ([1] if name not in ('field', 'generic_field') else []) + ([3, 4, 5] if snapshot else [3, 20, 21])
            expected.append((name, line(12 if snapshot else 44, trace)))
        calls = ['main :: proc() {']
        for name, _ in expected:
            setup = ('a := make(map[int][3]int); defer delete(a); a[0] = {3,4,5}'
                     if name == 'generic_map_row' else 'a := [1][3]int{{3,4,5}}')
            calls.append(f'{{ log: Log; {setup}; v := {name}(&log, &a); report(v, log) }}')
        calls.append('}\n')
        native_source = self.root / 'iteration.odin'
        native_source.write_text(prefix + '\n'.join(programs.pop('odin') + calls), encoding='utf-8')
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                reference_run = subprocess.run([os.environ.get('THOR_ODIN', 'odin'), 'run', str(native_source),
                                                '-file', *flags], cwd=self.root, capture_output=True, text=True, timeout=60)
                self.assertEqual(reference_run.returncode, 0, reference_run.stderr)
                self.assertEqual(reference_run.stdout.splitlines(), [wanted for _, wanted in expected])
                for kind, program in programs.items():
                    with self.subTest(iteration=kind):
                        self.verify(prefix + '\n'.join(program + calls), expected, flags)

    def test_computed_tuple_callbacks_in_switch_format_and_optional_paths(self):
        source = PRELUDE + """
Pair :: proc(log: ^Log, s: string) -> (int, int)
pair :: proc(log: ^Log, s: string) -> (int, int) { n := mark(log, 4, len(s)); return n, n+1 }
get :: proc(log: ^Log) -> Pair { _ = mark(log, 1, 0); return pair }
Maybe :: proc(log: ^Log, n: int) -> (int, int, bool)
maybe :: proc(log: ^Log, n: int) -> (int, int, bool) { x := mark(log, 4, n); return x, x+1, true }
get_maybe :: proc(log: ^Log) -> Maybe { _ = mark(log, 1, 0); return maybe }
main :: proc() {
    for i in 0..<3 {
        log: Log
        a, b := switch i {
            case 0: get(&log)(&log, f"{mark(&log, 2, 5):{mark(&log, 3, 2)}}")
            case 1: get_maybe(&log)(&log, mark(&log, 2, 4)) or_panic
            case: mark(&log, 7, 3), mark(&log, 8, 4)
        }
        report(10*a+b, log)
    }
}
"""
        expected = [('format', line(23, [1, 2, 3, 4])), ('optional', line(45, [1, 2, 4])),
                    ('default', line(34, [7, 8]))]
        for flags in ([], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(source, expected, flags)

    def test_filtered_map_and_spread(self):
        source = PRELUDE + """
chunk :: proc(log: ^Log, x: int) -> [2]int { _ = mark(log, 20+x, 0); return {x, x+1} }
main :: proc() {
    for mask in 0..<8 {
        log: Log
        m := map[int]int{mark(&log, 10+x, 0)=mark(&log, 20+x, x+1)
                         for x in mark(&log, 1, 0)..<mark(&log, 2, 3)
                         if (mark(&log, 3+x, mask) & (1 << uint(x))) != 0}
        report(10*len(m) + m[0], log)
        delete(m)
        log = {}
        values := [..chunk(&log, x) for x in mark(&log, 1, 0)..<mark(&log, 2, 3)
                   if (mark(&log, 3+x, mask) & (1 << uint(x))) != 0]
        total := sum_owned(values)
        report(total, log)
    }
}
"""
        expected = []
        for mask in range(8):
            items = [x for x in range(3) if mask & (1 << x)]
            for kind in ('map', 'spread'):
                trace = [1, 2]
                for x in range(3):
                    trace.append(3+x)
                    if x in items:
                        if kind == 'map':
                            trace.append(10+x)
                        trace.append(20+x)
                value = (11 + items[-1] if items else 0) if kind == 'map' else sum(2*x+1 for x in items)
                expected.append(((mask, kind), line(value, trace)))
        for flags in ([], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(source, expected, flags)

    def test_indexed_struct_assignment_and_short_circuited_slice(self):
        source = PRELUDE + """
Pair :: struct { a, b: int }
main :: proc() {
    for state in 0..<3 {
        for index in -2..<2 {
            log: Log
            pairs := [Pair{1, 2}, Pair{3, 4}]
            pairs[mark(&log, 1, index)] += {mark(&log, 2, 2) ** mark(&log, 3, state),
                                           mark(&log, 4, 5)}
            values := [mark(&log, 5, pairs[0].a), mark(&log, 6, pairs[1].a)]
            selected := mark(&log, 7, state) != 0 &&
                        mark(&log, 8, 3) in values[mark(&log, 9, -2):mark(&log, 10, 2)]
            report(int(selected) + 10*values[0] + 100*values[1] + 1000*pairs[0].b + 10000*pairs[1].b, log)
        }
    }
}
"""
        expected = []
        for state, index in itertools.product(STATES, range(-2, 2)):
            a, b = [1, 3], [2, 4]
            a[index] += 2**state
            b[index] += 5
            trace = list(range(1, 11 if state else 8))
            value = int(bool(state) and 3 in a) + 10*a[0] + 100*a[1] + 1000*b[0] + 10000*b[1]
            expected.append(((state, index), line(value, trace)))
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(source, expected, flags)
