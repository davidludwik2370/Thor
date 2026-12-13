"""Lifetime effects must survive scope exit, iteration, recursion and callbacks."""
import json
import unittest

from tests import test_cleanup_budgets as budgets
from tests import test_rust_compiler as base
from tests import test_vet_cleanup_limits as cleanup

RANDOM = '''package main
import rng "core:math/rand"
import "base:runtime"
'''
SEED = '''
    seed := rng.create(u64(42))
    context.random_generator = rng.default_random_generator(&seed)
'''
GENERATIONS = '''package main
new_table :: proc(n: int) -> map[int]int {
    out := make(map[int]int)
    out[0] = n
    return out
}
run :: proc(total: ^int) {
    for i in 0..<12 {
        m := new_table(i)
        total^ += m[0]
        delete(m)
    }
}
main :: proc() {}
'''


class ScopedEffectsTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    packet = budgets.CleanupBudgetTests.packet

    def clean(self, source):
        packet = self.packet(source)
        self.assertFalse(packet['errors'], packet)
        self.assertEqual(packet['memory_safety']['cleanup_budget_stops'], 0, packet)
        self.assertFalse(sum(packet['memory_safety']['leaks'].values()), packet)

    def reported(self, source, *codes):
        packet = self.packet(source)
        self.assertTrue(any(e['code'] in codes for e in packet['errors']), packet)

    def test_generator_scoped_shadow_and_defer(self):
        self.clean(RANDOM + 'main :: proc() {' + SEED + '''
    defer rng.reset(u64(1))
    {
''' + SEED.replace('seed', 'inner') + '''
        defer rng.reset(u64(2))
    }
    rng.reset(u64(3))
}
''')

    def test_generator_copies_retain_borrow(self):
        for expr in ['context.random_generator', 'context']:
            with self.subTest(expr=expr):
                ty = 'Random_Generator' if '.' in expr else 'Context'
                self.reported(RANDOM + 'escape :: proc() -> runtime.' + ty + ' {' + SEED +
                              '    copied := ' + expr + '\n    return copied\n}\nmain :: proc() {}\n',
                              'thor/lifetime')

    def test_released_helper_generations(self):
        self.clean(GENERATIONS)
        self.clean(GENERATIONS.replace('delete(m)', 'defer delete(m)'))

    def test_loop_must_preserve_aliases_and_missing_cleanup(self):
        self.reported(GENERATIONS.replace('delete(m)', 'alias := m; delete(m); total^ += alias[0]'),
                      'thor/lifetime')
        self.reported(GENERATIONS.replace('delete(m)', ''), 'thor/leak', 'thor/leak-unknown',
                      'thor/cleanup-incomplete')
        self.reported(GENERATIONS.replace('    for i', '    last: map[int]int\n    for i')
                      .replace('delete(m)', 'last = m; delete(m)')
                      .replace('    }\n}', '    }\n    total^ += last[0]\n}'),
                      'thor/lifetime', 'thor/lifetime-unknown')

    def test_recursive_borrow_through_helper(self):
        source = '''package main
import "core:testing"
record :: proc(t: ^testing.T, value: int) { testing.expect_value(t, value, 1) }
visit :: proc(t: ^testing.T, values: ^[5]int, depth: int) {
    if depth == 5 {record(t, values[0]); return}
    for i in 1..<4 {
        values[depth] = i
        visit(t, values, depth + 1)
    }
}
exercise :: proc(t: ^testing.T) {
    items: [5]int
    visit(t, &items, 0)
}
main :: proc() {}
'''
        self.clean(source)
        self.reported(source.replace('record ::', 'saved: ^testing.T\nrecord ::')
                      .replace('testing.expect_value(t, value, 1)', 'saved = t; _ = value'),
                      'thor/lifetime-unknown')

    def test_recursive_pointer_effects(self):
        source = '''package main
Box :: struct { data: []int }
step :: proc(handle: ^Box, count: ^int, n: int) {
    if n == 0 {count^ += 1; return}
    step(handle, count, n - 1)
}
main :: proc() {}
'''
        self.clean(source)
        self.reported(source.replace('count^ += 1', 'delete(handle.data)'), 'thor/lifetime-unknown')
        self.reported(source.replace('count^ += 1', 'count^ += 1; _ = new(int)'), 'thor/leak',
                      'thor/leak-unknown', 'thor/cleanup-incomplete')
        self.reported(source.replace('count^ += 1', 'free(count); count^ += 1'), 'thor/lifetime')

    def test_partial_transfer_from_slice(self):
        source = '''package main
take :: proc() -> map[int]int {
    slots := make([]map[int]int, 3)
    defer delete(slots)
    slots[0] = make(map[int]int)
    slots[1] = make(map[int]int)
    slots[2] = make(map[int]int)
    defer {for row in slots[1:] do delete(row)}
    return slots[0]
}
main :: proc() {
    for i in 0..<8 {
        first := take()
        first[i] = i
        delete(first)
    }
}
'''
        self.clean(source)
        self.clean(source.replace('map[int]int', '[]int').replace('make([]int)', 'make([]int, 8)'))
        self.reported(source.replace('return slots[0]', 'return slots[2]'), 'thor/lifetime')
        self.reported(source.replace('slots[1:]', 'slots[1:2]'), 'thor/leak', 'thor/leak-unknown')
        self.reported(source.replace('slots[2] = make(map[int]int)', 'slots[2] = slots[1]'),
                      'thor/lifetime')
        self.reported(source.replace('do delete(row)', '{ if len(row) > 1 do delete(row) }'),
                      'thor/leak', 'thor/leak-unknown', 'thor/cleanup-incomplete')

    def tracker(self):
        return '''package main
import "core:testing"
import "core:mem"
@(test)
check :: proc(t: ^testing.T) {
    client :: proc(t: ^testing.T) {
        data := make([]int, 4)
        delete(data)
    }
    verify :: proc(t: ^testing.T, tracker: ^mem.Tracking_Allocator) {
        testing.expect_value(t, len(tracker.allocation_map), 0)
        testing.expect(t, len(tracker.bad_free_array) == 0)
    }
    testing.expect_leaks(t, client, verify)
}
main :: proc() {}
'''

    def test_tracker_inspected_once_with_resolved_callbacks(self):
        self.clean(self.tracker())
        self.clean(self.tracker().replace('t, client, verify', 't, verifier=verify, client_test=client'))

    def test_tracker_opaque_or_escaping_inputs(self):
        source = self.tracker()
        self.reported(source.replace('@(test)', 'outside: ^mem.Tracking_Allocator\n@(test)')
                      .replace('testing.expect_value', 'outside = tracker\n        testing.expect_value'),
                      'thor/lifetime-unknown')
        self.reported(source.replace('@(test)', 'hook: proc(t: ^testing.T)\n@(test)')
                      .replace('t, client, verify', 't, hook, verify'), 'thor/lifetime-unknown')
        self.reported(source.replace('    testing.expect_leaks', '    x := new(int)\n    defer free(x)\n    testing.expect_leaks'),
                      'thor/lifetime-unknown')

    def test_tracker_reports_callback_mistakes(self):
        self.reported(self.tracker().replace('delete(data)', 'delete(data); _ = data[0]'), 'thor/lifetime')
        self.reported(self.tracker().replace('delete(data)', '_ = data'), 'thor/leak', 'thor/leak-unknown')

    def test_generator_alias_and_unreviewed_factory(self):
        source = RANDOM + 'main :: proc() {\n' + SEED + '    rng.reset(u64(1))\n}\n'
        self.clean(source.replace('context.random_generator', 'context . random_generator'))
        self.reported(source.replace('main ::', '''saved: runtime.Random_Generator
main ::''').replace('    rng.reset', '    saved = context.random_generator\n    rng.reset'),
                      'thor/lifetime')
        self.reported(source.replace('context.random_generator = rng.default_random_generator(&seed)',
                      'gen := rng.default_random_generator(&seed)\n    context.random_generator = gen'),
                      'thor/lifetime-unknown')

    def test_multiple_worker_batches_and_incomplete_teardown(self):
        source = cleanup.GROUP.replace('main ::', 'run_batch ::') + '''
main :: proc() {for i in 0..<12 {run_batch()}}
'''
        self.clean(source)
        packet = self.packet(source)
        self.assertEqual(packet['memory_safety']['verdict'], 'undetermined')
        self.reported(source.replace('for task in tasks do thread.destroy(task)', '_ = tasks'),
                      'thor/leak', 'thor/leak-unknown', 'thor/cleanup-incomplete')
        self.reported(source.replace('out^ = n', 'out^ = n; data := new(int); data^ = n'),
                      'thor/leak', 'thor/leak-unknown', 'thor/cleanup-incomplete')

    def test_released_generation_captured_in_defer(self):
        source = GENERATIONS.replace('    for i', '''    later: map[int]int
    defer delete(later)
    for i''').replace('        delete(m)', '        later = m\n        delete(m)')
        self.reported(source, 'thor/lifetime', 'thor/lifetime-unknown')

    def test_recursive_borrow_no_suppression_for_stale_pointer_or_effects(self):
        source = '''package main
Record :: struct { label: string }
visit :: proc(r: ^Record, tally: ^int, n: int) {
    if n <= 0 { tally^ += 1; return }
    visit(r, tally, n - 1)
}
use :: proc(r: ^Record) {
    count := new(int)
    visit(r, count, 12)
    free(count)
}
main :: proc() {}
'''
        self.clean(source)
        self.reported(source.replace('    free(count)\n', '').replace('    visit(r, count', '    free(count)\n    visit(r, count'),
                      'thor/lifetime')
        self.reported(source.replace('visit ::', 'saved: ^int\nvisit ::')
                      .replace('tally^ += 1', 'saved = tally'), 'thor/lifetime-unknown')
        self.reported(source.replace('visit(r, tally,', 'local := 0; visit(r, &local,'),
                      'thor/lifetime-unknown')

    def test_unknown_client_disabled_by_test_configuration(self):
        source = self.tracker().replace('@(test)', 'hook: proc(t: ^testing.T)\n@(test)').replace(
            't, client, verify', 't, hook, verify')
        for flag in ('false', 'true'):
            with self.subTest(tracking=flag):
                self.source.write_text(source)
                run = self.invoke('rust', 'vet', ['--vet=lifetime,leak', '--unverified', '-json-errors',
                                  '-define:ODIN_TEST_TRACK_MEMORY=' + flag])
                self.assertEqual(run.returncode, 0, run.stderr)
                packet = json.loads(run.stderr)
                errors = [e for e in packet['errors'] if e['code'] == 'thor/lifetime-unknown']
                self.assertEqual(bool(errors), flag == 'true', packet)

    def test_partitioned_cleanup_matrix(self):
        # Across every choice of survivor and cleanup timing, the exact
        # complement is safe. Releasing the survivor or skipping either
        # neighbor changes the expected diagnostic independently.
        for survivor in range(3):
            for deferred in (True, False):
                for change in [None, 0, 1, 2]:
                    with self.subTest(survivor=survivor, deferred=deferred, change=change):
                        released = {0, 1, 2} - {survivor}
                        if change is not None:
                            released.symmetric_difference_update({change})
                        loops = []
                        while released:
                            first = min(released)
                            end = first
                            while end in released:
                                released.remove(end)
                                end += 1
                            loops.append(f'for row in rows[{first}:{end}] do delete(row)')
                        body = '\n'.join(loops)
                        if deferred:
                            body = 'defer {\n' + body + '\n}'
                        source = '''package main
take :: proc() -> []int {
    rows := make([][]int, 3)
    defer delete(rows)
    rows[0] = make([]int, 1)
    rows[1] = make([]int, 2)
    rows[2] = make([]int, 3)
    result := rows[%d]
    %s
    return result
}
main :: proc() { x := take(); delete(x) }
''' % (survivor, body)
                        if change is None:
                            self.clean(source)
                        elif change == survivor:
                            self.reported(source, 'thor/lifetime')
                        else:
                            self.reported(source, 'thor/leak', 'thor/leak-unknown')

    def test_tracker_callback_order(self):
        source = self.tracker().replace('@(test)', 'saved: []int\n@(test)').replace(
            'delete(data)', 'saved = data; delete(data)').replace(
            'testing.expect_value', '_ = saved[0]\n        testing.expect_value')
        packet = self.packet(source)
        lines = [e['pos']['line'] for e in packet['errors'] if e['code'] == 'thor/lifetime']
        read = next(i for i, line in enumerate(source.splitlines(), 1) if 'saved[0]' in line)
        self.assertIn(read, lines, packet)
