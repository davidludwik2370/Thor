"""Project proofs for owned numeric values. Invalid variants are vetted only."""
from pathlib import Path
import unittest

from tests import test_vet_more_contracts as contracts


SAMPLE = Path(__file__).parents[1] / 'examples/big_integration/demo.thor'
VALUES = '''package main
import b "thor:basic"
main :: proc() {
    seed := Integer(5)
    defer delete(seed)
    xs := [seed, Integer(8)]
    defer for &number in xs { delete(number) }
    total := b.sum(xs[:])
    defer delete(total)
    best,ok := min(..xs[:])
    defer delete(best)
    assert(ok && total == 13 && best == seed)
    assert(seed in [4,5] && 8 in xs)
    b.print(total, best)
}'''
ROWS = '''package main
import b "thor:basic"
main :: proc(){
    Pair :: struct { title: string, part: Rational, count: Integer }
    q := Rational(1, 2)
    defer delete(q)
    n := Integer(21)
    defer delete(n)
    rs := [Pair{"a", q, n}, Pair{"b", q, n}]
    defer delete(rs[1].part)
    defer delete(rs[0].count)
    defer delete(rs[1].count)
    defer delete(rs[0].part)
    result := b.table(rs[:])
    defer delete(result)
    b.print(result)
}'''
FORMAT = '''package main
import f "core:fmt"
import numbers "thor:format"
main :: proc() {
    registry: map[typeid]f.User_Formatter
    numbers.add_big_formatters(&registry)
    f.set_user_formatters(&registry)
    defer numbers.destroy_formatter_registry(&registry)
    n := Rational(3,2)
    defer delete(n)
    f.println(n)
}'''
BOX = FORMAT.replace('registry: map[typeid]f.User_Formatter',
                     'registry := new(map[typeid]f.User_Formatter)\n    defer free(registry)').replace('&registry', 'registry')


class FormatNumbers(unittest.TestCase):
    setUpClass = classmethod(contracts.EntryContracts.setUpClass.__func__)
    setUp = contracts.EntryContracts.setUp
    invoke = contracts.EntryContracts.invoke
    reviewed_sdk = contracts.EntryContracts.reviewed_sdk
    packet = contracts.EntryContracts.packet
    rejected = contracts.EntryContracts.rejected

    def verified(self, source, leaks=0):
        result = self.packet(source, directory=True)
        m = result['memory_safety']
        self.assertEqual(m['verdict'], 'safe', m['undetermined'][:2])
        self.assertEqual(m['leaks'], {'definite': 0, 'unverified': leaks},
                         [(e['pos']['line'], e['code']) for e in result['errors']])
        self.assertFalse([e for e in result['errors'] if 'lifetime' in e['code']])
        self.assertEqual(m['cleanup_budget_stops'], 0)
        return result

    def test_examples_and_aliased_imports(self):
        self.reviewed_sdk()
        for name, source in [('integration', SAMPLE.read_text()), ('sums', VALUES), ('rows', ROWS),
                             ('stack', FORMAT), ('box', BOX)]:
            with self.subTest(name=name):
                self.verified(source)

    def test_independent_numeric_results_and_slot_cleanup(self):
        self.reviewed_sdk()
        split = VALUES.replace('for &number in xs { delete(number) }',
                               'delete(xs[1]); defer delete(xs[0])')
        self.verified(split)
        self.verified(VALUES.replace('total :=', 'xs[0] = seed; total :='))
        for cleanup in ('delete(xs[1])', 'delete(xs[0])', 'delete(best)', 'delete(total)'):
            with self.subTest(cleanup=cleanup):
                self.verified(split.replace('defer '+cleanup, ''), 1)
        self.verified(ROWS.replace('defer delete(rs[0].part)', ''), 1)
        self.verified(ROWS.replace('defer delete(rs[0].part)', '').replace('defer delete(rs[1].count)', ''), 2)

    def test_release_does_not_apply_to_another_owner(self):
        self.reviewed_sdk()
        for case in (
                VALUES.replace('defer delete(seed)', 'delete(seed)'),
                VALUES.replace('delete(number)', 'delete(seed)'),
                VALUES.replace('total :=', 'defer delete(xs[0]); total :='),
                VALUES.replace('total :=', 'other := xs; defer delete(other[0]); total :='),
                VALUES.replace('total :=', 'delete(xs[0]); total :='),
                VALUES.replace('total :=', 'delete(xs[0]); xs[0] = seed; total :='),
                ROWS.replace('rs[1].part', 'rs[0].part'),
                ROWS.replace('rs[1].count', 'rs[1].part'),
                ROWS.replace('result :=', 'delete(rs[0].part); result :='),
                ROWS.replace('defer delete(result)', 'delete(result)')):
            with self.subTest(source=case):
                self.rejected(case)

    def test_registry_does_not_escape_or_outlive_its_storage(self):
        self.reviewed_sdk()
        for case in (
                FORMAT.replace('defer numbers.destroy_formatter_registry(&registry)', ''),
                FORMAT.replace('f.set_user_formatters(&registry)', 'f.set_user_formatters(&registry)\n    f.set_user_formatters(&registry)'),
                FORMAT.replace('numbers.add_big_formatters(&registry)', 'alias := &registry; numbers.add_big_formatters(alias)'),
                FORMAT.replace('n :=', 'delete(registry); n :='),
                FORMAT.replace('n :=', 'f._user_formatters = nil; n :='),
                BOX.replace('defer free(registry)', '').replace('n :=', 'defer free(registry); n :='),
                BOX.replace('defer free(registry)', 'free(registry)')):
            with self.subTest(source=case):
                self.rejected(case)

    def test_component_copy_is_not_an_arbitrary_pointer_summary(self):
        self.reviewed_sdk()
        code = '''package main
import "core:fmt"
part :: proc(q: $F) -> Integer {return q.denominator}
main :: proc(){
    q := Rational(1, 5)
    v := part(&q)
    delete(q)
    defer delete(v)
    fmt.println(v)
}'''
        self.verified(code)
        self.rejected(code.replace('    delete(q)', '').replace('v :=', 'delete(q); v :='))
        self.rejected(code.replace('return q.denominator', 'delete(q^); return q.denominator'))

    def test_native_formatted_text_needs_its_own_cleanup(self):
        self.reviewed_sdk()
        source = BOX.replace('    f.println(n)', '''    text := f.aprintf("%d %v", Integer(12345678901234567890), Rational(22,13))
    defer delete(text)
    f.println(text)''')
        self.verified(source)
        self.rejected(source.replace('defer delete(text)', 'delete(text)'))
        self.rejected(source.replace('Rational(22,13)', 'n').replace('defer delete(n)', 'delete(n)'))
        leak = self.packet(source.replace('defer delete(text)', ''))
        self.assertGreater(sum(leak['memory_safety']['leaks'].values()), 0, leak['errors'])

    def test_registry_is_closed_to_application_callbacks(self):
        self.reviewed_sdk()
        source = FORMAT.replace('    f.println(n)', '''    err := f.register_user_formatter(typeid_of(int), numbers.format_value)
    f.println(err, n)''')
        self.rejected(source)

    def test_file_level_schema_and_conditional_release(self):
        self.reviewed_sdk()
        decl = next(line for line in ROWS.splitlines() if 'Pair ::' in line)
        source = ROWS.replace(decl, '').replace('main :: proc()', decl.strip()+'\nmain :: proc()')
        self.verified(source)
        self.rejected(source.replace('defer delete(rs[1].part)',
                                     'if n > 0 { defer delete(rs[1].part) }'))

    def test_literal_elements_survive_their_sources(self):
        self.reviewed_sdk()
        values = VALUES.replace('defer delete(seed)', '').replace(
            '    total :=', '    delete(seed)\n    total :='
        ).replace('best == seed', 'best == 5').replace('seed in [4,5] && ', '')
        rows = ROWS.replace('    defer delete(q)', '').replace('    defer delete(n)', '').replace(
            '    result :=', '    delete(q)\n    delete(n)\n    result :=')
        self.verified(values)
        self.verified(rows)

    def test_rational_reductions_preserve_original_slots(self):
        self.reviewed_sdk()
        rationals = VALUES.replace('Integer(5)', 'Rational(5,1)').replace(
            'Integer(8)', 'Rational(8,1)').replace('best == seed', 'best >= seed')
        for operation in ('min', 'max'):
            for cleanup in ('for &number in xs { delete(number) }', 'delete(xs[0]); defer delete(xs[1])'):
                with self.subTest(operation=operation, cleanup=cleanup):
                    code = rationals.replace('min(..', operation+'(..').replace(
                        'for &number in xs { delete(number) }', cleanup)
                    self.verified(code)
                    self.rejected(code.replace('best,ok :=', 'delete(xs[1]); best,ok :='))
