"""Cleanup accounting at procedure exits, value-only helpers and budget stops."""
import json
import os
import unittest

from tests import test_rust_compiler as base


# A zero-length first read, an error after a partial read, and EOF all return
# the same named header. Use the ordinary input file contract, with no GUI.
READ = '''import "core:os"
collect :: proc(f: ^os.File) -> (bytes: [dynamic]u8, err: os.Error) {
    chunk: [16]u8
    for {
        n, status := os.read(f, chunk[:])
        switch status {
        case nil:
            _, alloc_err := append(&bytes, ..chunk[:n])
            if alloc_err != nil { return bytes, alloc_err }
        case .EOF: return bytes, nil
        case: return bytes, status
        }
    }
}
'''

def budget_source():
    # Repetition is generated so the fixture does not depend on a timing race.
    return 'package main\nmain :: proc() { x: int\n' + 'x += 1\n' * 1600 + '_ = x\n}\n'


class CleanupBudgetTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def packet(self, source, selection='lifetime,leak', mode='show'):
        self.source.write_text(source)
        run = self.invoke('rust', 'vet', ['--vet='+selection, '--unverified='+mode, '-json-errors'])
        result = json.loads(run.stderr)
        self.assertEqual(run.returncode, 1 if mode == 'error' and result['error_count'] else
                         3 if result.get('memory_safety', {}).get('verdict') == 'unsafe' else 0, run.stderr)
        return result

    def test_cleanup_limits_have_independent_counts_and_strict_policy(self):
        # The second procedure has a concrete allocation with a missing transfer.
        mixed = budget_source() + 'take :: proc(keep: bool) -> ^int { p:=new(int); if keep {return p}; return nil }\n'
        for mode in ['summary', 'show', 'error']:
            packet = self.packet(mixed, mode=mode)
            cats = packet['unverified']['categories']
            stops = [e for e in packet['errors'] if e['code'] == 'thor/cleanup-incomplete']
            self.assertEqual(len(stops), 1, packet)
            self.assertEqual(stops[0]['type'], 'error' if mode == 'error' else 'info')
            self.assertEqual(stops[0]['reason'], 'analysis-limit')
            self.assertEqual(cats['cleanup_budget'], packet['memory_safety']['cleanup_budget_stops'])
            self.assertEqual(packet['memory_safety']['leaks']['unverified'], 1)
            self.assertEqual(cats['leak'], 1)
            self.assertEqual(packet['unverified']['locations'], 2)
        text = self.invoke('rust', 'vet', ['--vet=lifetime,leak'])
        self.assertIn('Cleanup analysis incomplete: 1 budget stop.', text.stderr)
        self.assertIn('Possible leaks: 1 finding', text.stderr)
        for selection, expected in [('lifetime', False), ('leak', True)]:
            packet = self.packet(budget_source(), selection)
            codes = {e['code'] for e in packet['errors']}
            self.assertEqual('thor/cleanup-incomplete' in codes, expected)
            self.assertNotIn('thor/leak-unknown', codes)

    def test_expression_depth_is_separate_from_possible_leaks(self):
        # Block the no-effects summary so the bounded value walker runs.
        expr = 'len(xs)' + ' + len(xs)' * 40
        p = self.packet('package main\nmain :: proc(){ xs := make([]int, 1); _ = ' + expr + '; delete(xs) }','leak')
        stops = [e for e in p['errors'] if e['code'] == 'thor/cleanup-incomplete']
        self.assertTrue(any('depth budget' in e['msgs'][0] for e in stops), p)
        self.assertNotIn('leak', p['unverified']['categories'])

    def test_project_budget_is_not_a_possible_leak(self):
        source = budget_source().replace('main ::', 'big ::') + 'main :: proc(){}\n'
        source += ''.join('visit_%d :: proc(){ big() }\n' % i for i in range(24))
        p = self.packet(source, 'leak')
        stops = [e for e in p['errors'] if e['code'] == 'thor/cleanup-incomplete']
        self.assertTrue(any('project analysis budget' in e['msgs'][0] for e in stops), stops)
        self.assertTrue(any('procedure analysis budget' in e['msgs'][0] for e in stops), stops)
        self.assertEqual(p['unverified']['categories'], {'cleanup_budget': len(stops)})

    def test_named_buffer_return_and_partial_read_error(self):
        body = 'main :: proc(){ data, err := collect(os.stdin); CLEAN; if err != nil {return}; _ = len(data) }'
        for decl, cleanup, clean in [
            (READ, 'defer delete(data)', True),
            (READ, '_ = data', False),
            (READ.replace('return bytes, alloc_err', 'return nil, alloc_err'), 'defer delete(data)', False),
        ]:
            p = self.packet('package main\n'+decl+body.replace('CLEAN', cleanup))
            leak = p['memory_safety']['leaks']
            self.assertEqual(sum(leak.values()) == 0, clean, p)
            self.assertEqual(p['memory_safety']['cleanup_budget_stops'], 0)

    def test_real_loop_exit_keeps_cleanup_obligations(self):
        for statement in ['break', 'switch i { case 1: break outer; case: return out }']:
            p = self.packet('''package main
build :: proc(i: int) -> (out: [dynamic]int) {
    outer: for { append(&out, 1); if i != 0 { return out }; STMT }
    return nil
}
main :: proc(){ data := build(0); defer delete(data) }
'''.replace('STMT',statement))
            self.assertGreater(sum(p['memory_safety']['leaks'].values()), 0, p)

    def test_cached_helpers_with_inline_union_and_fixed_history(self):
        declarations = '''Cell :: union {int, [3]int}
Board :: struct {cells: [3]Cell, moves: [dynamic; 4][2]int}
update :: proc(b: ^Board, flag := false) {
    clear(&b.moves)
    for cell, i in b.cells {
        n := cell.(int) or_continue
        append(&b.moves, {i,n})
        switch &v in b.cells[i] {
        case int: continue
        case [3]int: v[0] = 1
        }
    }
    b.cells[0] = switch { case flag: 1; case: 0 }
}
'''
        # Exercise the helper repeatedly from an interpreted caller. A summary
        # for the entire entry point would not exercise the per-call check.
        source = ('package main\n' + declarations + 'main :: proc(){ b:Board; '
                  'xs:=make([]int,1); _=len(xs); defer delete(xs)\n' + 'update(&b)\n'*40 + '}')
        self.source.write_text(source)
        profile = self.root / 'profile.json'
        run = self.invoke('rust', 'vet', ['--vet=lifetime,leak','--unverified','-json-errors'],
                          env={**os.environ, 'THOR_PROFILE': str(profile)})
        self.assertEqual(run.returncode, 0, run.stderr)
        p = json.loads(run.stderr)
        self.assertGreaterEqual(json.loads(profile.read_text())['counters'].get('lifetime.summary_applied',0),40)
        self.assertFalse(p['errors'], p)
        self.assertEqual(p['memory_safety']['cleanup_budget_stops'], 0)

    def test_reference_union_and_dynamic_history_remain_checked(self):
        p = self.packet('''package main
Cell :: union {int, []int}
use :: proc(cell: Cell) { row, ok := cell.([]int); if ok { _ = row[0] } }
main :: proc(){ row:=make([]int,2); cell:=Cell(row); delete(row); use(cell) }
''')
        self.assertTrue(p['memory_safety']['verdict'] == 'unsafe' or
                        any(e['code'] in ('thor/lifetime', 'thor/lifetime-unknown') for e in p['errors']),p)
        p = self.packet('''package main
Board :: struct { xs: [dynamic]int }
record :: proc(b:^Board){ append(&b.xs,1) }
main :: proc(){ b:Board; record(&b) }
''')
        self.assertGreater(sum(p['memory_safety']['leaks'].values()), 0, p)
