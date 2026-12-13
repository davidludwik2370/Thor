"""Map value copies, table-slot borrows, shallow cleanup and scope of the entry proof."""
import json
import unittest
from pathlib import Path

from tests import test_project_memory_verdict as verdict
from tests import test_rust_compiler as base


TABLE = 'm := make(map[int][]int); '
ROW = 'a := make([]int, 2); m[7] = a; '


class MapOwnershipTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = verdict.ProjectMemoryVerdictTests.check

    def test_copied_row_and_view_across_table_operations(self):
        for mutation in ['m[7] = replacement', 'delete_key(&m, 7)', 'clear(&m)', 'delete(m)']:
            for release_first in [False, True]:
                with self.subTest(mutation=mutation, release_first=release_first):
                    # Keep owners independent of insertion success and copy a subview.
                    body = TABLE + ROW + 'replacement := make([]int, 3); defer delete(replacement); '
                    body += 'v, ok := m[7]; if ok && len(v) > 0 { alias := v[:]; ' + mutation + '; '
                    ops = ['_ = alias[0]', 'delete(a)']
                    if release_first:
                        ops.reverse()
                    body += '; '.join(ops)
                    if mutation == 'delete(m)':
                        body += ' } else { delete(a); delete(m) }'
                    else:
                        body += ' } else { delete(a) }; delete(m)'
                    report = self.check(body, 'unsafe' if release_first else 'safe')
                    if release_first:
                        self.assertIn('release', report['trace'][-1]['message'].lower())
                    else:
                        self.assertEqual(report['leaks'], {'definite': 0, 'unverified': 0})

    def test_two_keys_and_remove_results_share_the_row_owner(self):
        prefix = TABLE + 'defer delete(m); ' + ROW + 'm[8] = a; prev, removed := delete_key(&m, 7); '
        self.check(prefix + 'v, ok := m[8]; if prev == 7 && ok { _ = removed[0]; _ = v[0] }; delete(a)', 'safe')
        self.check(prefix + 'if prev == 7 { delete(removed); v, ok := m[8]; if ok { _ = v[0] } }', 'unsafe')
        self.check(TABLE + 'defer delete(m); _, absent := delete_key(&m, 9); delete(absent)', 'safe')

    def test_entry_address_reads_replacement_or_loses_layout_proof(self):
        prefix = TABLE + ROW + 'defer delete(a); p := &m[7]; '
        self.check(prefix + 'if p != nil { m[7] = a; _ = p^[0] }; delete(m)', 'safe')
        # A stable slot contains the replacement row, including its own release state.
        self.check(TABLE + ROW + 'b := make([]int, 2); p := &m[7]; if p != nil { m[7] = b; '
                   'delete(b); _ = p^[0] }; delete(m); delete(a)', 'unsafe')
        for change in ['m[8]=a', 'delete_key(&m, 7)', 'clear(&m)']:
            with self.subTest(change=change):
                report = self.check(prefix + 'if p != nil { ' + change + '; _ = p^ }; delete(m)', 'undetermined')
                self.assertTrue(any('entry address' in r['message'] for r in report['undetermined']), report)
        report = self.check(prefix + 'delete(m); if p != nil { _ = p^ }', 'unsafe')
        self.assertIn('released map table', report['trace'][-1]['message'])

    def test_shallow_table_operations_do_not_reclaim_rows(self):
        for op in ['delete_key(&m, 7)', 'clear(&m)', 'm[7] = other']:
            with self.subTest(op=op):
                extra = 'other := make([]int, 1); defer delete(other); ' if 'other' in op else ''
                r = self.check(TABLE + ROW + extra + op + '; delete(m)', 'safe')
                self.assertEqual(r['leaks'], {'definite': 1, 'unverified': 0}, r)
        self.check(TABLE + ROW + 'delete(m); delete(m); delete(a)', 'unsafe')

    def test_failed_map_insertion_preserves_the_unstored_row_obligation(self):
        body = TABLE + 'defer delete(m); m[7] = make([]int, 2); delete(m[7])'
        r = self.check(body, 'safe')
        self.assertEqual(r['leaks'], {'definite': 0, 'unverified': 1})
        # Either way a named owner can be cleaned up exactly once.
        r = self.check(TABLE + 'defer delete(m); ' + ROW + 'delete(a)', 'safe')
        self.assertEqual(r['leaks'], {'definite': 0, 'unverified': 0})
        r = self.check(TABLE + 'defer delete(m); m[7]=make([]int, 2); delete_key(&m, 7)', 'safe')
        self.assertEqual(r['leaks'], {'definite': 1, 'unverified': 0})

    def test_shared_row_leak_counts_and_diagnostics_point_to_its_origin(self):
        self.source.write_text("""package main
main :: proc() {
    m := make(map[int][]int)
    defer delete(m)
    a := make([]int, 2)
    m[3] = a
    m[9] = a
    delete_key(&m, 3)
    clear(&m)
}
""")
        run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
        self.assertEqual(run.returncode, 0, run.stderr)
        packet = json.loads(run.stderr)
        self.assertEqual(packet['memory_safety']['leaks'], {'definite': 1, 'unverified': 0})
        leaks = [e for e in packet['errors'] if e.get('code') == 'thor/leak']
        self.assertEqual([e['pos']['line'] for e in leaks], [5])
        self.assertIn(leaks[0]['related'][0]['pos']['line'], (6, 7))

    def test_table_backing_is_owned_from_the_first_successful_insertion(self):
        for decl in ['m: map[int]int', 'm := make(map[int]int)']:
            with self.subTest(decl=decl):
                empty = self.check(decl + '; _ = len(m)', 'safe')
                self.assertEqual(empty['leaks'], {'definite': 0, 'unverified': 0})
                for erase in ['', '; clear(&m)', '; delete_key(&m, 7)']:
                    r = self.check(decl + '; m[7]=3' + erase, 'safe')
                    self.assertEqual(r['leaks'], {'definite': 1, 'unverified': 0})

    def test_key_identity_zero_values_and_scoped_cleanup(self):
        for keytype, first, other in [('int', '-3', '5'), ('string', '"ok"', '"else"')]:
            with self.subTest(key=first):
                table = f'm ~:= make(map[{keytype}]int); '
                self.check(table + f'm[{first}] = 9; _, ok := m[{other}]; if ok {{ delete(m) }}; '
                           f'_, v := delete_key(&m, {first}); _ = v; _ = len(m)', 'safe')
        self.check(TABLE + 'copy := m; delete(copy)', 'undetermined')
        self.check(TABLE + 'delete(m)', 'undetermined', flags=['-no-bounds-check'])
        # A user procedure of the same name can have arbitrary effects.
        r = self.check(TABLE + ROW + 'delete_key(&m, 7); delete(a); delete(m)', 'undetermined',
                       declarations='delete_key :: proc(t: ^map[int][]int, k: int) { delete(t^[k]) }')
        self.assertTrue(r['undetermined'])

    def test_typed_map_membership_and_writing_through_entry_address(self):
        setup = 'm: map[int][]int; defer delete(m); a := make([]int, 3); defer delete(a); '
        self.check(setup + 'm[0] = a; p := &m[0]; if p != nil { p^ = nil; delete(p^); _ = a[0] }', 'safe')
        self.check(setup + 'm[0]=a; if 0 in m { delete(m[0]) }; if 1 not_in m { _ = a[0] }', 'unsafe')
        self.check(setup + 'm[0]=a; p:=&m[0]; if p!=nil { clear(&m); p^ = nil }', 'undetermined')
        self.check('m:=make(map[int]int); m[5]=2; p:=&m[5]; delete(m); if p!=nil { p^=0 }', 'unsafe')

    def test_unknown_keys_capacity_and_distinct_tables(self):
        setup = TABLE + ROW + 'alias := m[7]; other := make(map[int][]int); other[7]=a; '
        self.check(setup + 'delete_key(&other,7); delete(other); _=alias[0]; delete(a); delete(m)', 'safe')
        self.check(setup + 'delete(a); _=other[7][0]; delete(m); delete(other)', 'unsafe')
        self.check('m:=make(map[int]int, 4); delete(m)', 'undetermined')
        self.check('m:=make(map[string]int); k:=choose(); m[k]=42; delete(m)', 'undetermined',
                   declarations='choose :: proc()->string { return "key" }')
        # Removal of an absent key cannot invalidate an existing slot.
        self.check(TABLE + ROW + 'p:=&m[7]; delete_key(&m,8); if p!=nil { _=p^ }; delete(a); delete(m)', 'safe')

    def test_row_subviews_and_independent_callers(self):
        pre = TABLE + 'a := make([]int,4); if len(a)>2 { m[7]=a[1:3]; '
        self.check(pre + 'v, ok:=m[7]; delete_key(&m,7); if ok { consume(v) } }; delete(a); delete(m)',
                   'safe', declarations='consume :: proc(xs: []int) { _=xs[0] }')
        self.check(pre + 'v, ok:=m[7]; if ok { consume(v, a) } }; delete(m)', 'unsafe',
                   declarations='consume :: proc(xs, owner: []int) { delete(owner); _=xs[0] }')
        self.check(pre + 'v, ok:=m[7]; if ok { delete(v) } }; delete(m)', 'undetermined')
        self.check('m:=make(map[int][]rune); defer delete(m); r:=make([]rune,2); m[1]=r; '
                   '_, old:=delete_key(&m,1); delete(r); _=old[0]', 'unsafe')

    def test_optional_lookup_and_reinsertion_do_not_revive_a_stale_slot(self):
        self.check(TABLE + ROW + 'p:=&m[7]; if p!=nil { delete_key(&m,7); m[7]=a; _=p^ }; '
                   'delete(m); delete(a)', 'undetermined')
        report = self.check(TABLE + ROW + 'if 7 in m { delete_key(&m,7); m[7]=a; '
                            'q:=&m[7]; if q!=nil { _=q^[0] } }; delete(m); delete(a)', 'safe')
        self.assertEqual(report['leaks'], {'definite': 0, 'unverified': 0})

    def test_all_feature_probes(self):
        path = Path(__file__).resolve().parents[1] / 'docs/validation/project-memory-verdict-sketch-probes.json'
        probes = json.loads(path.read_text())
        expected = {'borrowed_tail': 'safe', 'map_slices': 'safe', 'cycle': 'safe', 'callback': 'safe'}
        self.assertEqual(expected.keys(), probes.keys())
        for name, target in expected.items():
            with self.subTest(name=name):
                self.source.write_text(probes[name]['source'])
                run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
                self.assertEqual(run.returncode, 0, run.stderr)
                packet = json.loads(run.stderr)
                self.assertEqual(packet['memory_safety']['verdict'], target)
                if name in ('map_slices', 'cycle', 'callback'):
                    self.assertEqual(packet.get('unverified', {}).get('count', 0), 0, packet)

    def test_replacements_share_layout_facts_and_branch_budget(self):
        updates = '; '.join(f'm[0]={i}' for i in range(40))
        self.check('m:=make(map[int]int); defer delete(m); m[0]=0; if 0 in m { ' + updates + ' }', 'safe')
        # Each independent first insertion can succeed or fail. Hitting the
        # execution budget must never certify an unexplored stale slot access.
        maps = '; '.join(f'm{i}:=make(map[int]int); defer delete(m{i}); m{i}[0]={i}' for i in range(6))
        self.check(maps, 'safe')
        # The slot requires a concrete layout proof. The pending branches
        # must remain open even when all completed lookups were harmless.
        r = self.check(maps + '; p:=&m0[0]; if p!=nil { _=p^ }', 'undetermined')
        self.assertTrue(any('32 executions' in gap['message'] for gap in r['undetermined']))

    def test_native_shallow_semantics(self):
        self.source.write_text('''package main
import "core:fmt"
main :: proc() {
    m := make(map[int][]int)
    a := make([]int, 2); defer delete(a)
    b := make([]int, 3); defer delete(b)
    a[0] = 11; b[0] = 23
    m[7] = a
    old := m[7]
    slot := &m[7]
    m[7] = b
    current := slot^[0]
    k, removed := delete_key(&m, 7)
    delete(m)
    fmt.println(old[0], current, removed[0], k)
}
''')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.strip(), '11 23 23 7')
