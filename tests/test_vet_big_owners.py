"""Composed logical-number contracts. Only vet the rejected programs."""
import unittest

from tests import test_vet_more_contracts as contracts
from tests import test_vet_tour as tour


class NumericOwnership(unittest.TestCase):
    setUpClass = classmethod(contracts.EntryContracts.setUpClass.__func__)
    setUp = contracts.EntryContracts.setUp
    invoke = contracts.EntryContracts.invoke
    reviewed_sdk = contracts.EntryContracts.reviewed_sdk
    packet = contracts.EntryContracts.packet
    rejected = contracts.EntryContracts.rejected
    stage_tour = tour.WalkthroughProofs.stage_tour

    def safe(self, source):
        self.reviewed_sdk()
        packet = self.packet(source, directory=True)
        report = packet['memory_safety']
        self.assertEqual(report['verdict'], 'safe', report['undetermined'][:2])
        return packet

    def variants(self, source, pairs):
        self.safe(source)
        for before, after in pairs:
            with self.subTest(change=after):
                self.assertEqual(source.count(before), 1)
                self.rejected(source.replace(before, after))

    def test_full_walkthrough_under_one_budget(self):
        # Give the entire demo time to run under parallel load. Vet still
        # gets its ordinary analysis budget and must finish with no stops.
        self.command_timeout = 120
        self.stage_tour()
        packet = self.safe((tour.SAMPLE / 'demo.thor').read_text())
        report = packet['memory_safety']
        self.assertEqual(report['leaks'], {'definite': 0, 'unverified': 0}, packet['errors'])
        self.assertEqual(report['cleanup_budget_stops'], 0, packet['errors'])

    def test_header_generation_and_clone(self):
        code = '''package main
import p "thor:pure"
main :: proc() {
    Pair :: struct { weight: Rational }
    x := Pair{Rational(3,4)}
    a := x
    b := a
    u := b.weight
    v := p.clone(a)
    defer delete(x.weight)
    defer delete(u)
    defer p.destroy(v)
    assert(b.weight == Rational(3,4))
    x.weight += 1
    assert(v.weight == u)
}'''
        self.variants(code, [
            ('v.weight == u', 'a.weight == u'),
            ('v.weight == u', 'b.weight == u'),
            ('p.clone(a)', 'a'),
            ('defer delete(x.weight)', 'delete(x.weight)'),
            ('x.weight += 1', 'b.weight += 1'),
            ('defer p.destroy(v)', 'defer p.destroy(v); defer delete(v.weight)'),
            ('x.weight += 1', 'delete(a.weight)'),
        ])

    def test_vector_and_owner_order(self):
        code = '''package main
main :: proc() {
    xs := [Integer(7), Integer(9)]
    defer for &item in xs { delete(item) }
    saved := xs[-1]
    defer delete(saved)
    xs[0] = xs[1]
    out: [dynamic]Integer
    defer delete(out)
    defer for &v in out { delete(v) }
    append(&out, saved, xs[0])
    out[0] *= 2
    assert(out[0] != saved)
}'''
        self.variants(code, [
            ('defer delete(saved)', 'delete(saved)'),
            ('defer delete(out)\n    defer for &v in out { delete(v) }',
             'defer for &v in out { delete(v) }; defer delete(out)'),
            ('out[0] *= 2', 'delete(out[0])'),
            ('xs[0] = xs[1]', 'delete(xs[1]); xs[0] = xs[1]'),
            ('out[0] *= 2', 'defer for &w in out { delete(w) }'),
            ('append(&out, saved, xs[0])', 'delete(out); append(&out, saved, xs[0])'),
        ])

    def test_single_key_value_and_retired_slot(self):
        code = '''package main
main :: proc() {
    ledger: map[string]Integer
    defer delete(ledger)
    ledger["key"] = Integer(19)
    ledger["key"] += 2
    saved := ledger["key"]
    defer delete(saved)
    delete(ledger["key"])
    assert(saved == 21)
}'''
        self.variants(code, [
            ('assert(saved == 21)', 'assert(saved == ledger["key"])'),
            ('delete(ledger["key"])', 'delete(ledger["key"]); delete(ledger["key"])'),
            ('ledger["key"] += 2', 'ledger["other"] += 2'),
            ('saved := ledger["key"]', 'saved := ledger["unknown"]'),
            ('defer delete(ledger)', 'delete(ledger)'),
        ])

    def test_checked_variadic_and_method(self):
        code = '''package main
Op :: struct { eval: proc(self: ^Op, value: Integer) -> Integer }
twice :: proc(self: ^Op, value: Integer) -> Integer { return value * 2 }
add :: proc(xs: ..Integer) -> Integer {
    acc := Integer(0)
    defer delete(acc)
    for x in xs { acc += x }
    return acc
}
main :: proc(){
    n := Integer(3)
    defer delete(n)
    sum := add(n, 2, 1)
    defer delete(sum)
    op := Op{twice}
    product := op->eval(sum)
    defer delete(product)
    assert(product == 12)
}'''
        self.variants(code, [
            ('defer delete(n)', 'delete(n)'),
            ('defer delete(sum)', 'delete(sum)'),
            ('return value * 2', 'ptr:^int; return Integer(ptr^)'),
            ('product :=', 'op.eval = nil; product :='),
        ])
        # The type checker rejects attempts to consume a borrowed parameter
        # before a project verdict can be produced.
        for text, name in [('return value * 2', 'value'), ('acc += x', 'x')]:
            with self.subTest(borrowed=name):
                self.source.write_text(code.replace(text, f'delete({name}); {text}'))
                result = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn('numeric value is borrowed', result.stderr)

    def test_table_cleanup_is_separate_from_slot_cleanup(self):
        code = '''package main
main :: proc() {
    ledger: map[string]Integer
    defer delete(ledger)
    ledger["x"] = Integer(9)
    ledger["x"] = ledger["x"] + 1
    delete(ledger["x"])
}'''
        full = self.safe(code)
        self.assertEqual(full['memory_safety']['leaks']['unverified'], 0, full['errors'])
        missing = self.safe(code.replace('delete(ledger["x"])', ''))
        self.assertGreater(missing['memory_safety']['leaks']['unverified'], 0, missing)

    def test_materialized_tree_and_logical_control_flow(self):
        code = '''package main
import p "thor:pure"
Report :: struct { total: Integer, values: []Integer }
report :: fn() -> Report {
    xs := make([]Integer, 1)
    xs[0] = Integer(6)
    return {Integer(3), xs}
}
main :: proc(){
    a := #run report()
    b := #run report()
    defer p.destroy(a)
    defer p.destroy(b)
    a.total += 1
    a.values[0] += 1
    assert(b.total == 3 && b.values[0] == 6)
}'''
        self.variants(code, [
            ('defer p.destroy(a)', 'p.destroy(a)'),
            ('defer p.destroy(b)', 'defer p.destroy(b); defer p.destroy(b)'),
            ('b := #run report()', 'b := a'),
            ('a.total += 1', 'delete(a.total); a.total += 1'),
            ('a.values[0] += 1', 'delete(a.values); a.values[0] += 1'),
        ])

    def test_switch_values_and_lazy_arms(self):
        code = '''package main
main :: proc(){
    a := Integer(2)
    b := Integer(3)
    defer delete(a)
    defer delete(b)
    c := true ? a : b
    defer delete(c)
    n := Integer("bad") or_else Integer(8)
    defer delete(n)
    x := switch a {
        case 1..<4: b + c
        case: panic("unexpected")
    }
    defer delete(x)
    a, b = switch { case a < b: b, a + 1; case: a, b }
    a = switch { case false: Integer(4); case: break }
    assert(x == 5 && n == 8)
}'''
        self.variants(code, [
            ('defer delete(c)', 'delete(c)'),
            ('defer delete(b)', 'delete(b)'),
            ('defer delete(a)', 'delete(a)'),
            ('defer delete(n)', 'delete(n)'),
            ('defer delete(x)', 'delete(x)'),
        ])

    def test_sorted_borrows_and_empty_reductions(self):
        code = '''package main
import b "thor:basic"
main :: proc(){
    items := [Integer(5), Integer(-4)]
    defer for &item in items { delete(item) }
    lo := min(**items)
    magnitude := abs(items[1])
    limited := clamp(items[0], -3, 1)
    defer delete(lo)
    defer delete(magnitude)
    defer delete(limited)
    empty: []Integer
    n, ok := max(..empty)
    defer delete(n)
    ys := b.sorted(items[:])
    defer delete(ys)
    assert(!ok && n == 0 && lo == ys[0])
    assert(magnitude == 4 && limited == 1)
}'''
        self.variants(code, [
            ('defer delete(ys)', 'delete(ys)'),
            ('defer delete(ys)', 'defer delete(ys); items[1] += 1'),
            ('defer delete(ys)', 'defer delete(ys); ys[0] += 1'),
            ('defer delete(ys)', 'defer delete(ys); delete(ys[0])'),
            ('defer delete(limited)', 'delete(limited)'),
        ])

    def test_compile_time_selection_uses_exact_constants(self):
        code = '''package main
BASE :: Integer(999999999999999999999999999999)
NEXT :: BASE + 1
main :: proc(){
    CHOICE :: #switch BASE {
        case 0..<4: Integer(0)
        case: NEXT
    }
    when NEXT > BASE {
        assert(CHOICE == NEXT)
    } else {
        nonexistent_procedure()
    }
}'''
        packet = self.safe(code)
        self.assertFalse([e for e in packet['errors'] if 'lifetime' in e['code'] or 'leak' in e['code']])
        active = code.replace('NEXT > BASE', 'NEXT < BASE').replace(
            'nonexistent_procedure()', 'xs := make([]int, 2); delete(xs); delete(xs)')
        self.rejected(active)

    def test_owner_generation_through_copy_chains(self):
        # The header at each hop must refer to the original generation.
        # A field read or deep clone of the last live header is independent.
        for depth in (1, 3):
            aliases = '\n    '.join(f'r{i+1} := r{i}' for i in range(depth))
            for update in ('r0.x = Integer(12)', 'r0.x += 1'):
                with self.subTest(depth=depth, update=update):
                    code = f'''package main
import tree "thor:pure"
main :: proc(){{
    Cell :: struct {{ x: Integer }}
    r0 := Cell{{Integer(7)}}
    defer delete(r0.x)
    {aliases}
    saved := r{depth}.x
    other := tree.clone(r{depth})
    defer delete(saved)
    defer tree.destroy(other)
    {update}
    current := r0
    assert(current.x != saved && other.x == saved)
}}'''
                    self.variants(code, [
                        ('current.x != saved', f'r{depth}.x != saved'),
                        ('other.x == saved', 'r1.x == saved'),
                    ])
