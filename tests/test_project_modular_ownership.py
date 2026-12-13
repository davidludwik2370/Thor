"""Project proofs with independent callers. Negative controls only run static checks."""
import json
from itertools import product
import unittest

from tests import test_vet_capabilities as floor
from tests import test_rust_compiler as base

HELPERS = """package main
fresh :: proc() -> []int { return make([]int, 4) }
put :: proc(xs: []int) { xs[0] = 42 }
view :: proc(xs: []int) -> []int { return xs[:] }
discard :: proc(xs: []int) { delete(xs) }
release :: proc(xs: []int) { discard(xs) }
"""

ROWS = HELPERS + """
drain :: proc(table: [][]int) {
    for row in table { release(row) }
}
main :: proc() {
    rows := make([][]int, 200)
    defer delete(rows)
    for i in 0..<len(rows) { rows[i] = fresh() }
    for buffer in rows { put(buffer) }
    drain(rows)
}
"""

BRANCH = HELPERS + """
choose :: proc(a, b: []int, flag: bool) {
    if flag { discard(a) } else { discard(b) }
    if !flag { put(a); discard(a) } else { put(b); discard(b) }
}
main :: proc() {
"""


def graph(stack=False, count=14, after=''):
    program = """package main
Branch :: struct { left, right: ^Branch, n: int }
sum :: proc(p: ^Branch) -> int {
    if p == nil { return 0 }
    return p.n + sum(p.left) + sum(p.right)
}
main :: proc() {
"""
    addr = '&' if stack else ''
    for i in range(count):
        program += f'a{i}: Branch\n' if stack else f'a{i} := new(Branch) or_panic\n'
        program += f'a{i}.n = 1\n'
        if i:
            for field in ('left', 'right'):
                program += f'a{i}.{field} = {addr}a{i-1}\n'
    program += f'_ = sum({addr}a{count-1})\n{after}\n'
    if not stack:
        program += ''.join(f'free(a{i})\n' for i in range(count))
    return program + '}\n'


def spec(clauses):
    return 'contract={' + ', '.join('.' + c for c in clauses.split(', ') if c) + '}'


class ModularOwnership(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    packet = floor.CapabilityFloor.packet
    clean = floor.CapabilityFloor.clean

    def verdict(self, program, expected):
        result = self.packet(program)['memory_safety']
        self.assertEqual(result['verdict'], expected, result)
        self.assertEqual(bool(result['trace']), expected == 'unsafe', result)
        return result

    def reject(self, program, message, line=2):
        self.source.write_text(program)
        run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
        self.assertNotIn(run.returncode, (0, 3), run.stderr)
        error = json.loads(run.stderr)['errors'][0]
        self.assertIn('contract:', error['msgs'][0])
        self.assertIn(message, error['msgs'][0])
        self.assertEqual(error['pos']['line'], line)

    def test_independent_calls_rebind_owners(self):
        # Six independent allocation choices already exceed the path budget.
        main = ''.join(f'a{i} := fresh(); _ = len(view(a{i})); release(a{i})\n'
                       for i in range(24))
        self.clean(HELPERS + 'main :: proc() {\n' + main + '}')
        for site in ('put(b)', 'release(a)', '_ = b[0]'):
            with self.subTest(site=site):
                self.verdict(HELPERS + 'main :: proc() {a := fresh(); b := view(a); release(a); '
                             + site + '}', 'unsafe')

    def test_fresh_distinct_rows_are_drained_through_a_header_alias(self):
        self.clean(ROWS)
        self.clean(ROWS.replace(', 4)', ', 4) or_panic').replace(', 200)', ', 200) or_panic'))
        self.clean(ROWS.replace('drain(rows)', 'alias := rows; drain(alias)'))
        self.clean(ROWS.replace('rows := make', 'rows ~:= make').replace('defer delete(rows)', ''))
        self.clean(ROWS.replace('200', '100000').replace('[]int', '[]i32'))

    def test_each_slot_must_receive_and_release_a_distinct_owner(self):
        for change in (
            ROWS.replace('rows[i]', 'rows[0]'),
            ROWS.replace('for i in', 'shared := fresh(); for i in').replace('= fresh() }', '= shared }'),
            ROWS.replace('drain(rows)', 'drain(rows); drain(rows)'),
            ROWS.replace('drain(rows)', ''),
            ROWS.replace('release(row)', 'release(row); break'),
            ROWS.replace('drain(rows)', 'drain(rows); for row in rows { put(row) }'),
            ROWS.replace('0..<len', '1..<len'),
        ):
            with self.subTest(program=change):
                self.verdict(change, 'undetermined')

    def test_recursive_reduction_shares_work_on_live_subgraphs(self):
        for stack in (False, True):
            with self.subTest(stack=stack):
                self.clean(graph(stack))
        self.verdict(graph(count=2).replace('_ = sum(a1)', 'a0.left = a1; _ = sum(a1)'), 'undetermined')

    def test_recursive_results_and_liveness_do_not_survive_the_call(self):
        for site in ('a0', 'a7'):
            with self.subTest(site=site):
                program = graph().replace(f'free({site})', f'free({site}); _ = sum(a13)')
                self.verdict(program, 'unsafe')
        # 2^14-1 becomes 2^14-1 + 2^13 when the shared leaf doubles.
        for value, expected in ((16383, 'safe'), (24575, 'unsafe')):
            with self.subTest(value=value):
                self.verdict(graph(after=f'a0.n = 2\nif sum(a13) == {value} {{ free(a13) }}'), expected)

    def test_only_a_stable_guard_resolves_conditional_consumption(self):
        calls = ''.join(f'a{i}:=fresh(); b{i}:=fresh(); choose(a{i},b{i},len(a{i})>0)\n' for i in range(7))
        self.clean(BRANCH + calls + '}')
        self.clean(BRANCH.replace('if flag', 'if !flag').replace('if !flag { put', 'if flag { put') + calls + '}')
        single = BRANCH + calls.splitlines()[0] + '\n}'
        self.verdict(single.replace('if !flag', 'if flag'), 'unsafe')
        self.verdict(single.replace('choose(a0,b0', 'choose(a0,a0'), 'unsafe')
        self.verdict((BRANCH + calls + '}').replace('if !flag', 'if len(b) == 0'), 'undetermined')

    def test_branch_ownership_matrix(self):
        # For both values of the same guard, compare the independently
        # selected release sites. A repeated release has a reachable trace.
        for neg1, neg2, swap, arg in product((False, True), repeat=4):
            first, second = ('!flag' if neg else 'flag' for neg in (neg1, neg2))
            left, right = ('a', 'b') if swap else ('b', 'a')
            call = f'choose(x, y, {str(arg).lower()})'
            program = HELPERS + f"""
choose :: proc(a, b: []int, flag: bool) {{
    if {first} {{ release(a) }} else {{ release(b) }}
    if {second} {{ release({left}) }} else {{ release({right}) }}
}}
main :: proc() {{
    x := fresh()
    y := fresh()
    {call}
}}
"""
            initially_released = 'a' if arg != neg1 else 'b'
            finally_released = left if arg != neg2 else right
            with self.subTest(first=first, second=second, swap=swap, arg=arg):
                self.verdict(program, 'unsafe' if initially_released == finally_released else 'safe')

    def test_contracts_compose_and_use_formal_names(self):
        program = ROWS
        for proc, contract in [('drain', 'drain(table)'), ('fresh', 'return_owned'),
                               ('view', 'read(xs), return_view(xs)'), ('put', 'write(xs)'),
                               ('discard', 'consume(xs)'), ('release', 'consume(xs)')]:
            program = program.replace(proc + ' ::', f'@({spec(contract)})\n{proc} ::')
        self.clean(program)
        self.clean(program.replace('xs', 'buffer').replace('table', 'grid'))
        self.reject(program.replace('drain(rows)', 'drain(rows); drain(rows)'), 'earlier drains',
                    program[:program.index('drain(rows)')].count('\n') + 1)

    def test_native_slice_permissions_and_mixed_calls(self):
        program = """package main
@(contract={.read(values)})
first :: proc(#ro values: []int) -> int { return values[0] }
@(contract={.write(values)})
increment :: proc(#mut values: []int) { values[0] += 1 }
@(contract={.read(src), .write(dst)})
copy_one :: proc(src, dst: []int) { dst[0] = first(src) }
main :: proc() {
    x := make([]int, 4) or_panic
    increment(x)
    copy_one(x, x)
    _ = first(x)
    delete(x)
}
"""
        self.clean(program)
        self.reject(program.replace('write(dst)', 'read(dst)'), 'written', 6)

    def test_contract_checks_transitive_effects_and_named_input_origin(self):
        program = """package main
@(contract={.read(source), .read(other), .return_view(source)})
forward :: proc(source, other: []int) -> []int { return borrow(source) }
borrow :: proc(value: []int) -> []int { return value[1:] }
main :: proc() {
    a := make([]int, 4)
    b := make([]int, 5)
    _ = len(forward(a, b))
    delete(b)
    delete(a)
}
"""
        self.clean(program)
        self.reject(program.replace('borrow(source)', 'borrow(other)'), 'Result ownership')
        self.reject(program.replace('return value[1:]', 'value[0] = 7; return value[1:]'), 'written')

    def test_recursive_contract_is_a_checked_induction(self):
        program = floor.example('recursive-view')
        self.clean(program)
        self.clean(program.replace('@(', '@(private, ').replace('[]int', '[]u8'))
        self.clean(program.replace('200)', '200) or_panic'))
        unchecked = self.packet(program, flags=['-no-bounds-check'])['memory_safety']
        self.assertEqual(unchecked['verdict'], 'undetermined')
        self.assertTrue(any('-no-bounds-check' in e['message'] for e in unchecked['undetermined']))
        self.verdict(program.replace('@(contract={.read(xs), .return_view(xs)})', ''), 'undetermined')
        line = program[:program.index('_ = last[0]')].count('\n') + 1
        self.reject(program.replace('_ = last[0]', 'delete(data); _ = last[0]'), 'live owner', line)
        self.reject(program.replace('_ = last[0]', 'delete(last)'), 'whole owner', line)
        extra = program.replace('read(xs)', 'read(xs), .read(other)').replace('xs: []', 'xs, other: []')
        extra = extra.replace('suffix(data)', 'suffix(data, data)').replace('suffix(xs[1:])', 'suffix(xs[1:], other)')
        self.clean(extra)
        for old, new, message in [('return xs }', 'return other }', 'base case'),
                                  ('xs[1:]', 'other[1:]', 'recursive call')]:
            with self.subTest(message=message):
                line = next(i for i, line in enumerate(extra.splitlines(), 1) if old in line)
                self.reject(extra.replace(old, new), message, line)

    def test_mismatches_are_errors_even_on_uncalled_helpers(self):
        for claim, body, message in (
            ('read(xs)', 'xs[0] = 2', 'written'),
            ('write(xs)', 'delete(xs)', 'released'),
            ('consume(xs)', '_ = len(xs)', 'borrowed'),
            ('read(xs)', 'temp := xs; delete(temp)', 'released'),
            ('read(xs), return_owned', 'return xs', 'Result ownership'),
            ('read(xs), return_view(xs)', 'return make([]int, 3)', 'Result ownership'),
        ):
            out = ' -> []int' if body.startswith('return') else ''
            program = f'package main\n@(unused, {spec(claim)})\nf :: proc(xs: []int){out} {{ {body} }}\nmain :: proc() {{}}'
            with self.subTest(claim=claim, body=body):
                self.reject(program, message)

    def test_contract_spelling_and_placement(self):
        for claim, message in [('read(missing)', 'Unknown parameter'), ('read(xs), write(xs)', 'Duplicate'),
                               ('retain(xs)', 'Unknown operation'), ('', 'nonempty'),
                               ('consume(xs), return_view(xs)', 'live source'),
                               ('return_owned, return_owned', 'one result')]:
            with self.subTest(claim=claim):
                self.reject(f'package main\n@({spec(claim)})\nf :: proc(xs: []int) {{}}\nmain :: proc() {{}}', message)
        for target in ['f :: fn(xs: []int) -> int { len(xs) }', 'n := 3']:
            self.reject('package main\n@(contract={.read(xs)})\n'+target+'\nmain :: proc() {}', 'proc')

    def test_unsupported_explicit_contract_is_a_build_error(self):
        program = """package main
@(contract={.read(xs)})
unsupported :: proc(xs: []int) { for x in xs { _ = &x } }
main :: proc() {}
"""
        self.reject(program, 'Cannot verify the body', 3)
        self.reject(program.replace('proc() {}', 'proc() {a:=make([]int,2);delete(a);_=a[0]}'),
                    'Cannot verify the body', 3)

    def test_attribute_is_erased_and_apply_preserves_it(self):
        program = floor.example('recursive-view').replace('_ = last[0]', 'if len(last) != 1 { panic("wrong suffix") }')
        self.source.write_text(program)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
        result = self.invoke('rust', 'vet', ['--apply'])
        self.assertEqual(result.returncode, 0, result.stderr)
        text = self.source.read_text()
        self.assertIn('@(contract={.read(xs), .return_view(xs)})', text)
        self.assertIn('suffix :: proc', text)
