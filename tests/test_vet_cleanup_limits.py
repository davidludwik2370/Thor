"""Independent cleanup proofs must account for every owner and every exit."""
import json
import os
import unittest

from tests import test_cleanup_budgets as budgets
from tests import test_project_owned_collections as collections
from tests import test_rust_compiler as base


GROUP = '''package main
import "core:thread"
write_number :: proc(out: ^int, n: int) { out^ = n }
main :: proc() {
    numbers: [4]int
    tasks: [4]^thread.Thread
    for i in 0..<4 {
        tasks[i] = thread.create_and_start_with_poly_data2(&numbers[i], i, write_number)
    }
    thread.join_multiple(..tasks[:])
    defer {
        for task in tasks do thread.destroy(task)
    }
}
'''


def table_source():
    table = ''.join('    {"key%d", "name%d"},\n' % (i, i) for i in range(300))
    return '''package main
Pair :: struct {key, name: string}
DATA :: []Pair {
''' + table + '''}
visit :: proc(index: int, label: string) {
    for item in DATA {
        if item.key != label {continue}
        _ = len(item.name) + index
    }
}
main :: proc(){ visit(0, "key1") }
'''


def renderer():
    return ('''package main
import rl "vendor:raylib"
draw :: proc(n: i32) {
''' + '    rl.DrawRectangle(n, n, 8, 4, rl.RED)\n' * 32 + '''}
main :: proc() {
    rl.InitWindow(640, 480, "Audit")
    if !rl.IsWindowReady() {return}
    xs: [dynamic]int
    defer delete(xs)
    append(&xs, 1)
    rl.BeginDrawing()
''' + '    draw(4)\n' * 22 + '''
    rl.EndDrawing()
    rl.CloseWindow()
}
''')


class VetCleanupLimitsTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    packet = budgets.CleanupBudgetTests.packet
    reviewed_sdk = collections.OwnedCollectionTests.reviewed_sdk
    reviewed_raylib = collections.OwnedCollectionTests.reviewed_raylib

    def require_graphics_contract(self):
        if not self.reviewed_raylib():
            self.skipTest('Structural graphics proof needs the reviewed Raylib SDK')

    def profiled(self, source):
        self.source.write_text(source)
        profile = self.root / 'profile.json'
        run = self.invoke('rust', 'vet', ['--vet=lifetime,leak', '--unverified', '-json-errors'],
                          env={**os.environ, 'THOR_PROFILE': str(profile)})
        self.assertIn(run.returncode, (0, 3), run.stderr)
        return json.loads(run.stderr), json.loads(profile.read_text())['counters']

    def complete(self, packet):
        safety = packet['memory_safety']
        self.assertEqual(safety['cleanup_budget_stops'], 0, packet)
        self.assertEqual(sum(safety['leaks'].values()), 0, packet)

    def incomplete(self, packet):
        safety = packet['memory_safety']
        self.assertTrue(safety['cleanup_budget_stops'] or sum(safety['leaks'].values()), packet)

    def test_literal_table_and_forwarded_comparisons(self):
        source = table_source() + ''.join(
            'entry_%d :: proc(i: int) { visit(i, "key%d") }\n' % (i, i) for i in range(70))
        result, counts = self.profiled(source)
        self.complete(result)
        self.assertGreater(counts.get('lifetime.literal_tables', 0), 0, counts)
        self.assertGreaterEqual(counts.get('lifetime.forwarded_roots', 0), 70, counts)
        result = self.packet(source + 'extra :: proc(i:int){ visit(i,"key1"); a:=new(int); a^=i }\n')
        self.assertGreater(sum(result['memory_safety']['leaks'].values()), 0, result)

    def test_table_keeps_static_storage_provenance(self):
        source = table_source().replace('visit(0, "key1")', 'delete(DATA[1].name)')
        result = self.packet(source)
        self.assertTrue(any(e['code'].startswith('thor/lifetime') for e in result['errors']), result)

    def test_expensive_read_only_helper_checks_live_inputs(self):
        source = ('''package main
fold :: proc(xs: []int) -> int {
    marker := "input"
    n := len(marker)
    for x in xs { n += x }
''' + '    n += len(xs)\n' * 360 + '''    return n
}
main :: proc() {
    xs := make([]int, 3)
    defer delete(xs)
''' + '    _ = fold(xs)\n' * 20 + '}\n')
        result, counts = self.profiled(source)
        self.complete(result)
        self.assertGreaterEqual(counts.get('lifetime.closed_calls', 0), 20, counts)
        result = self.packet(source.replace('defer delete(xs)', 'alias := xs; delete(xs)').replace('fold(xs)', 'fold(alias)'))
        self.assertTrue(result['memory_safety']['verdict'] == 'unsafe' or
                        any(e['code'] == 'thor/lifetime' for e in result['errors']), result)

    def test_worker_group_full_fill_join_and_destroy(self):
        for source in (GROUP, GROUP.replace('i, write_number', 'int(i+1), write_number')):
            result, counts = self.profiled(source)
            self.assertGreater(counts.get('lifetime.worker_groups', 0), 0, result)
            self.complete(result)
            self.assertNotEqual(result['memory_safety']['verdict'], 'safe')

    def test_worker_group_is_not_applied_to_partial_or_aliased_handles(self):
        for old, new in [('0..<4', '0..<3'), ('tasks[:]', 'tasks[1:]'), ('tasks[:]', 'tasks[:3]'),
                         ('tasks[i]', 'tasks[0]'), ('&numbers[i]', '&numbers[0]'),
                         ('thread.join_multiple(..tasks[:])', ''),
                         ('for task in tasks do thread.destroy(task)', '_ = tasks'),
                         ('thread.join_multiple', 'alias := tasks; _ = alias; thread.join_multiple')]:
            with self.subTest(change=(old,new)):
                result, counts = self.profiled(GROUP.replace(old, new))
                self.assertEqual(counts.get('lifetime.worker_groups', 0), 0, result)
                self.assertNotEqual(result['memory_safety']['verdict'], 'safe')
                if new == '_ = tasks':
                    self.incomplete(result)

    def test_completed_scope_and_missing_or_late_cleanup(self):
        self.require_graphics_contract()
        source = renderer()
        result = self.packet(source)
        self.assertEqual(result['memory_safety']['verdict'], 'safe', result)
        self.complete(result)
        for replacement in ['', 'other: [dynamic]int; defer delete(other)',
                            'if rl.WindowShouldClose() {rl.CloseWindow(); return}; defer delete(xs)']:
            with self.subTest(replacement=replacement):
                result = self.packet(source.replace('defer delete(xs)', replacement))
                self.incomplete(result)

    def test_coverage_does_not_extend_to_uncalled_root(self):
        self.require_graphics_contract()
        source = renderer() + 'unused :: proc(){ n := 1\n' + 'n += 2\n' * 1600 + '_ = n\n}\n'
        result = self.packet(source)
        self.assertGreater(result['memory_safety']['cleanup_budget_stops'], 0, result)

    def test_heap_worker_arrays_and_callback_leak(self):
        source = (GROUP.replace('numbers: [4]int', 'numbers := make([]int, 4)')
                  .replace('tasks: [4]^thread.Thread', 'tasks := make([]^thread.Thread, 4)')
                  .replace('thread.destroy(task)', 'thread.destroy(task)\n        delete(tasks)\n        delete(numbers)'))
        result, counts = self.profiled(source)
        self.assertGreater(counts.get('lifetime.worker_groups', 0), 0, result)
        self.complete(result)
        for omit in ('delete(tasks)', 'delete(numbers)'):
            with self.subTest(omit=omit):
                result = self.packet(source.replace(omit, ''))
                self.assertGreater(sum(result['memory_safety']['leaks'].values()), 0, result)
        result = self.packet(GROUP.replace('out^ = n', 'out^ = n; a := new(int); a^ = n'))
        self.assertGreater(sum(result['memory_safety']['leaks'].values()), 0, result)

    def test_result_transfer_also_requires_caller_cleanup(self):
        self.require_graphics_contract()
        declarations = '''package main
import "core:fmt"
import "core:strings"
label :: proc() -> string {
    b: strings.Builder
    strings.write_rune(&b, 'x')
    return strings.to_string(b)
}
'''
        source = renderer().replace('package main', declarations)
        source = source.replace('rl.EndDrawing()', 'rl.EndDrawing()\n    USE')
        for use, complete in [('text := label(); defer delete(text); fmt.println(text)', True),
                              ('fmt.println(label())', False),
                              ('text := label(); fmt.println(text)', False)]:
            with self.subTest(use=use):
                result = self.packet(source.replace('USE', use))
                if complete:
                    self.complete(result)
                else:
                    self.incomplete(result)

    def test_nested_drain_and_outer_release_are_independent(self):
        self.require_graphics_contract()
        source = renderer().replace('draw ::', collections.TYPES + 'draw ::')
        source = source.replace('xs: [dynamic]int', collections.BANKS + collections.OPERATIONS + '    xs: [dynamic]int')
        result = self.packet(source)
        self.assertEqual(result['memory_safety']['verdict'], 'safe', result)
        self.complete(result)
        for omit in ('drain(&one);', 'drain(&two);', 'delete(one);', 'delete(two)'):
            with self.subTest(omit=omit):
                result = self.packet(source.replace(omit, ''))
                self.incomplete(result)

    def test_resource_guards_cover_both_outcomes(self):
        self.require_graphics_contract()
        source = renderer().replace('rl.', 'rt.').replace('import rl "vendor:raylib"', collections.RAY)
        resource = '''target := rt.LoadRenderTexture(32,64)
    if !rt.IsRenderTextureValid(target) {
        rt.UnloadRenderTexture(target)
        rt.CloseWindow()
        return
    }
    im := rt.LoadImageFromTexture(target.texture)
    if rt.IsImageValid(im) { rt.UnloadImage(im) }
'''
        source = source.replace('rt.BeginDrawing()', resource + '    rt.BeginDrawing()')
        source = source.replace('rt.EndDrawing()', 'rt.EndDrawing()\n    rt.UnloadRenderTexture(target)')
        result = self.packet(source)
        self.assertEqual(result['memory_safety']['verdict'], 'safe', result)
        self.complete(result)
        unload = 'rt.UnloadRenderTexture(target)'
        for path, variant in [('image', source.replace('rt.UnloadImage(im)', '')),
                              ('failure', source.replace(unload, '', 1)),
                              ('success', source.replace('    '+unload+'\n    rt.CloseWindow()', '    rt.CloseWindow()'))]:
            with self.subTest(path=path):
                result = self.packet(variant)
                self.incomplete(result)

    def test_unchecked_build_does_not_inherit_checked_cleanup_proof(self):
        self.require_graphics_contract()
        self.source.write_text(renderer())
        # The reviewed Raylib startup contract is configuration-specific.
        # Neither an unreviewed SDK configuration nor unchecked execution
        # can borrow a successful entry proof from the default invocation.
        for flags, checked in [([], True), (['-disable-assert'], False),
                               ([f for f in base.UNCHECKED if not f.startswith('-o:')], False), ([], True)]:
            with self.subTest(flags=flags):
                run = self.invoke('rust','vet',['--vet=lifetime,leak','--unverified','-json-errors', *flags])
                self.assertEqual(run.returncode, 0, run.stderr)
                packet = json.loads(run.stderr)
                if checked:
                    self.complete(packet)
                else:
                    self.assertEqual(packet['memory_safety']['verdict'], 'undetermined', packet)
                    self.incomplete(packet)

    def test_cleanup_only_stays_independent_of_display_mode(self):
        self.require_graphics_contract()
        for mode in ('summary', 'show', 'error'):
            with self.subTest(mode=mode):
                result = self.packet(renderer(), 'leak', mode)
                self.assertFalse(result['errors'], result)
                missing = self.packet(renderer().replace('defer delete(xs)', ''), 'leak', mode)
                self.assertIn('thor/cleanup-incomplete', [e['code'] for e in missing['errors']])
                self.assertFalse(any('_proof_sites' in e for e in missing['errors']))
