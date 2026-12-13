"""Caller cleanup for independent fn trees and reused local procedure proofs."""
import json
import unittest

from tests import test_vet_more_contracts as contracts

HEADER = '''package main
import own "thor:pure"
'''
RECORD = HEADER + '''
Log :: struct { name: string, labels: []string, counts: []int }
report :: fn(text: string) -> Log {
    names := make([]string, 2)
    names[0] = own.clone(text)
    names[1] = own.clone(text)
    counts := make([]int, 3)
    for i in 0..<len(counts) { counts[i] = i }
    return {name=f"log {text}", labels=names, counts=counts}
}
'''
BIG = HEADER + '''
Stats :: struct { n: Integer, r: Rational, rows: []Integer }
numbers :: fn() -> Stats {
    xs := make([]Integer, 2)
    xs[0] = Integer(11)
    xs[1] = Integer(13)
    return {Integer(123456789012345678901234567890), Rational(2, 3), xs}
}
'''


class CallerCleanup(unittest.TestCase):
    setUpClass = classmethod(contracts.EntryContracts.setUpClass.__func__)
    setUp = contracts.EntryContracts.setUp
    invoke = contracts.EntryContracts.invoke
    packet = contracts.EntryContracts.packet
    reviewed_sdk = contracts.EntryContracts.reviewed_sdk

    def vet(self, declarations, body):
        return self.packet(declarations + '\nmain :: proc() {\n' + body + '\n}\n')

    def clean(self, declarations, body):
        result = self.vet(declarations, body)
        self.assertFalse([e for e in result['errors'] if e['code'].startswith(
            ('thor/leak', 'thor/lifetime', 'thor/cleanup'))], result['errors'])
        self.assertEqual(result['memory_safety']['cleanup_budget_stops'], 0)

    def missed(self, declarations, body):
        result = self.vet(declarations, body)
        findings = [e for e in result['errors'] if e['code'].startswith('thor/leak')]
        self.assertTrue(findings, result)
        return findings

    def test_equal_occurrences_are_distinct_and_assignment_is_shallow(self):
        code = '''input := "abcd"
        a := report(input)
        b := own.clone(a)
        c := #run report("abcd")
        alias := a
        defer own.destroy(alias)
        defer own.destroy(b)
        defer own.destroy(c)
        b.counts[0] = 42'''
        self.clean(RECORD, code)
        for name in ('alias', 'b', 'c'):
            with self.subTest(missing=name):
                self.missed(RECORD, code.replace(f'defer own.destroy({name})', ''))

    def test_destroying_a_copy_does_not_free_the_original(self):
        self.clean(RECORD, '''a := report("x")
            b := own.clone(a)
            own.destroy(b)
            _ = a.labels[0]
            own.destroy(a)''')
        for effect in ('own.destroy(b)', '_ = b.labels[0]', '_ = b.counts[1]'):
            with self.subTest(effect=effect):
                result = self.vet(RECORD, 'a := report("x"); b := a; own.destroy(a); ' + effect)
                self.assertTrue(any(e['code'] == 'thor/lifetime' for e in result['errors']), result)

    def test_displaced_children_and_incomplete_release(self):
        prefix = 'a := report("x"); '
        for action in ('a.labels[0] = own.clone("new"); own.destroy(a)',
                       'a.labels = nil; own.destroy(a)',
                       'delete(a.name); delete(a.counts); delete(a.labels)',
                       'if len(a.name) > 0 { own.destroy(a) }'):
            with self.subTest(action=action):
                self.missed(RECORD, prefix + action)

    def test_slice_after_user_defer_and_zero_sized_rows(self):
        code = HEADER + '''
Empty :: struct {}
slots :: fn(n:int) -> []Empty { return make([]Empty, n) }
values :: fn() -> []int {
    a := own.clone([]int{1,2,3})
    defer a[1] = 44
    return a
}
'''
        self.clean(code, '''a := #run values()
            defer own.destroy(a)
            z := #run slots(3)
            defer own.destroy(z)''')
        self.clean(code, 'z := #run slots(3); _ = len(z)')
        self.missed(code, 'a := #run values(); _ = len(a)')

    def test_number_tree_copies(self):
        code = '''first := #run numbers()
            second := #run numbers()
            defer own.destroy(first)
            defer own.destroy(second)
            first.n += 1
            first.rows[0] += 3'''
        self.clean(BIG, code)
        self.missed(BIG, code.replace('defer own.destroy(second)', ''))

    def test_scalar_clone_and_shadowing(self):
        self.clean(HEADER, 'a := own.clone("hello"); defer own.destroy(a)')
        self.missed(HEADER, 'a := own.clone("hello"); _ = a')
        self.missed(HEADER + 'destroy :: proc(a:string) { _ = len(a) }\n',
                    'a := own.clone("hello"); defer destroy(a)')

    def test_isolated_calls_leave_budget_for_caller(self):
        # Many calls, one proof. A late sibling still needs its own cleanup.
        op = 'work :: proc() { a := make([]int, 5); defer delete(a); a[1] = 8 }\n'
        calls = 'work()\n' * 80
        self.clean(HEADER + op, calls)
        self.missed(HEADER + op, calls + 'lost := make([]int, 3); _ = lost')

    def test_ambient_effects_are_replayed(self):
        # The no-argument helper has no visible leak by itself. It does
        # invalidate the caller's live temporary storage.
        code = HEADER + 'reset :: proc() { free_all(context.temp_allocator) }\n'
        result = self.vet(code, 'a := make([]int, 2, context.temp_allocator); reset(); _ = a[0]')
        self.assertTrue(any(e['code'] == 'thor/lifetime' for e in result['errors']), result)

    def test_global_storage_is_replayed(self):
        code = HEADER + '''saved: []int
clear :: proc() { delete(saved) }
'''
        result = self.vet(code, 'saved = make([]int, 1); clear(); _ = saved[0]')
        self.assertTrue(any(e['code'] == 'thor/lifetime' for e in result['errors']), result)

    def test_positional_allocator_alias_and_runtime_reserve(self):
        self.clean(HEADER, '''temp := context.temp_allocator
            a := make([]int, 3, temp)
            a[0] = 1
            free_all(temp)''')
        self.clean(HEADER, 'a := make([dynamic]int, len=0, cap=0); _ = len(a)')
        for args in ('0, reserve', 'len=0, cap=reserve', 'len=0, cap=4'):
            with self.subTest(args=args):
                self.missed(HEADER, f'reserve := 4; a := make([dynamic]int, {args}); _ = len(a)')

    def test_destroy_checks_the_allocator_for_reconstructed_storage(self):
        code = RECORD.replace('package main', 'package main\nimport "base:runtime"')
        setup = '''context.allocator = runtime.heap_allocator()
            a := #run report("x")
        '''
        self.clean(code, setup + 'defer own.destroy(a); context.allocator = context.temp_allocator')
        result = self.vet(code, setup + 'context.allocator = context.temp_allocator; own.destroy(a)')
        self.assertTrue(any(e['code'] == 'thor/lifetime' and 'allocator does not match' in str(e['msgs'])
                            for e in result['errors']), result)

    def test_partial_and_ambiguous_views_do_not_discharge_a_tree(self):
        for view in ('a.labels[:1]', 'a.labels[1:]', 'a.labels[:n]'):
            with self.subTest(view=view):
                self.missed(RECORD, f'a := report("y"); n := 1; a.labels = {view}; own.destroy(a)')

    def test_bad_cleanup_is_not_a_reusable_proof(self):
        self.missed(HEADER + 'work :: proc() { lost := make([]int, 2); _ = lost }\n',
                    'work(); work()')
        self.clean(HEADER, 'a := own.clone([]int{1,2}); defer own.destroy(a)')
        self.clean(HEADER, 'empty := own.clone(""); _ = len(empty)')

    def test_number_only_clone_needs_its_own_cleanup(self):
        self.reviewed_sdk()
        body = '''Box :: struct { value: Integer }
            a := Box{Integer(7)}
            defer delete(a.value)
            b := own.clone(a)
            defer own.destroy(b)
            b.value += 1'''
        self.clean(HEADER, body)
        findings = self.missed(HEADER, body.replace('defer own.destroy(b)', ''))
        self.assertTrue(any(e['pos']['line'] == 8 for e in findings), findings)

    def test_leak_only_uses_entry_cleanup_evidence_without_a_verdict(self):
        self.reviewed_sdk()
        clean = HEADER + '''Box :: struct { value: Integer }
main :: proc() {
    a := Box{Integer(7)}
    defer delete(a.value)
    b := own.clone(a)
    defer own.destroy(b)
    b.value += 1
}'''
        for source, missing in (
                (clean, False),
                (clean.replace('defer own.destroy(b)', ''), True),
                ('package main\nmain :: proc(){ x:=make([]int,2); delete(x); _=x[0] }', False)):
            with self.subTest(source=source):
                self.source.write_text(source)
                result = self.invoke('rust', 'vet', ['--vet=leak', '--unverified', '-json-errors'])
                self.assertEqual(result.returncode, 0, result.stderr)
                packet = json.loads(result.stderr or '{}')
                self.assertNotIn('memory_safety', packet)
                codes = [e['code'] for e in packet.get('errors', [])]
                self.assertEqual(codes, ['thor/leak-unknown'] if missing else [])

    def test_named_numeric_field_from_another_file(self):
        self.reviewed_sdk()
        (self.app / 'types.thor').write_text('package main\nPrice :: struct { rate: Rational }\n')
        code = HEADER + '''main :: proc() {
    a := Price{rate=Rational(5, 3)}
    defer delete(a.rate)
    b := own.clone(a)
    defer own.destroy(b)
    b.rate += 1
}'''
        packet = self.packet(code, directory=True)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        self.assertEqual(packet['memory_safety']['leaks'], {'unverified': 0, 'definite': 0})
        missing = self.packet(code.replace('defer own.destroy(b)', ''), directory=True)
        self.assertGreater(missing['memory_safety']['leaks']['unverified'], 0, missing)
        shared = self.packet(code.replace('own.clone(a)', 'a'), directory=True)
        self.assertNotEqual(shared['memory_safety']['verdict'], 'safe', shared)

    def test_runtime_cleanup_matches_the_proof(self):
        # The tracking allocator is confined to this test program. Run
        # successful paths only, with checks independent of assertion flags.
        code = RECORD.replace('package main', 'package main\nimport "core:mem"') + '''
exercise :: proc(text: string) {
    original := report(text)
    defer own.destroy(original)
    copy := own.clone(original)
    defer own.destroy(copy)
    folded := #run report("i")
    defer own.destroy(folded)
    copy.counts[0] = 33
    if original.counts[0] != 0 || folded.counts[0] != 0 || copy.labels[1] != text {
        panic("independent results")
    }
}
main :: proc() {
    backing := context.allocator
    tracker: mem.Tracking_Allocator
    mem.tracking_allocator_init(&tracker, backing, backing)
    defer mem.tracking_allocator_destroy(&tracker)
    context.allocator = mem.tracking_allocator(&tracker)
    exercise("i")
    exercise("")
    if tracker.current_memory_allocated != 0 || len(tracker.bad_free_array) != 0 {
        panic("caller cleanup")
    }
}'''
        self.source.write_text(code)
        for flags in ([], ['-disable-assert'], contracts.base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', 'run', ['-thread-count:1', *flags])
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, '')
