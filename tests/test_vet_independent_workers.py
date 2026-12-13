"""Disjoint slots, private effects and join/cleanup. Negative programs are only vetted."""
from itertools import product
import json
import unittest

from tests import test_vet_workers as workers


CELLS = '''package main
import t "core:thread"
bump :: proc(p: ^int) { p^ += 1 }
main :: proc() {
    size :> 3
    handles := make([]^t.Thread, size)
    counters := make([]int, size)
    defer {
        for h in handles { if h != nil do t.destroy(h) }
        delete(handles)
        delete(counters)
    }
    for n in 0..<size {
        handles[n] = t.create_and_start_with_poly_data(&counters[n], bump)
        if handles[n] == nil { bump(&counters[n]) }
    }
    for h in handles { if h != nil do t.join(h) }
    _ = counters[0]
}
'''

HISTOGRAM = '''package main
import t "core:thread"
import "core:fmt"
import s "core:slice"
Counts :: map[int]int
Batch :: [dynamic; 4]int
less :: proc(a,b: int) -> bool { return a < b }
suffix :: proc(items: []int) -> []int { return items[1:] }
fill :: proc(dst: ^Counts, seed: int) {
    xs: Batch
    append(&xs, seed)
    append(&xs, 3)
    s.sort_by(xs[:], less)
    part :> suffix(xs[:])
    for x in part { dst[x] = dst[x]+1 }
}
reduce :: proc(acc: ^Counts, src: Counts) {
    for key, n in src { acc[key] = acc[key]+n }
}
compute :: proc(count: int) -> Counts {
    rows := make([]Counts, count)
    handles := make([]^t.Thread, count)
    defer {
        for h in handles { if h != nil { t.destroy(h) } }
        for row in rows[1:] do delete(row)
        delete(rows)
        delete(handles)
    }
    for i in 0..<count {
        v := i+1
        handles[i] = t.create_and_start_with_poly_data2(&rows[i], v, fill)
        if handles[i] == nil { fill(&rows[i], v) }
    }
    for h in handles { if h != nil { t.join(h) } }
    merged := rows[0]
    for row in rows[1:] { reduce(&merged, row) }
    return merged
}
N :: 4
show :: proc(count := N) {
    total :> compute(count)
    defer delete(total)
    names :> []string{"first", "second"}
    for flag in ([]bool{true, false}) {
        v := total[3] or_continue
        fmt.printfln("%v %.2f", names[0], f32(v))
    }
}
main :: proc() { show() }
'''


class IndependentWorkers(unittest.TestCase):
    setUpClass = classmethod(workers.Workers.setUpClass.__func__)
    setUp = workers.Workers.setUp
    invoke = workers.Workers.invoke
    packet = workers.Workers.packet
    reviewed_sdk = workers.Workers.reviewed_sdk
    verdict = workers.Workers.verdict
    safe = workers.Workers.safe
    rejected = workers.Workers.rejected
    variants = workers.Workers.variants

    def test_private_outputs(self):
        self.reviewed_sdk()
        for src in (CELLS, HISTOGRAM):
            with self.subTest(source=src[:90]):
                packet = self.packet(src, directory=True)
                self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet['memory_safety']['undetermined'][:2])
                self.assertEqual(packet['memory_safety']['leaks'], {'definite': 0, 'unverified': 0})
                self.assertEqual(packet['memory_safety']['cleanup_budget_stops'], 0)
                self.assertFalse([e['msgs'][0] for e in packet['errors'] if 'lifetime' in e['code']])

    def test_partition_identity(self):
        # Vet the program without launching it. The bound changes by six
        # orders of magnitude but the proof still needs just one iteration.
        self.safe(CELLS.replace('size :> 3', 'size :> 1000000'))
        self.variants(CELLS, [
            ('0..<size', '1..<size'),
            ('0..<size', '0..<size-1'),
            ('make([]int, size)', 'make([]int, size+1)'),
            ('handles[n] = t.', 'handles[0] = t.'),
            ('&counters[n], bump', '&counters[0], bump'),
            ('&counters[n], bump', '&counters[-1], bump'),
            ('for n in', 'alias := counters; _ = alias; for n in'),
            ('handles[n] = t.', 'if n == 1 do continue; handles[n] = t.'),
            ('handles[n] = t.', 'n := 0; handles[n] = t.'),
            ('for h in handles { if h != nil do t.join', '_ = counters[0]; for h in handles { if h != nil do t.join'),
        ])

    def test_nil_paths_and_synchronization(self):
        self.reviewed_sdk()
        for success, dispose, fallback in product(('!=', '=='), ('!=', '=='), ('==', '!=')):
            with self.subTest(join=success, destroy=dispose, fallback=fallback):
                code = (CELLS.replace('h != nil do t.join', f'h {success} nil do t.join')
                        .replace('h != nil do t.destroy', f'h {dispose} nil do t.destroy')
                        .replace('handles[n] ==', f'handles[n] {fallback}'))
                m = self.verdict(code)
                self.assertEqual(m['verdict'] == 'safe', (success, dispose, fallback) == ('!=', '!=', '=='), m)
        self.variants(CELLS, [
            ('if h != nil do t.join(h)', 't.join(h)'),
            ('if h != nil do t.destroy(h)', 't.destroy(h)'),
            ('t.join(h)', 't.destroy(h)'),
            ('t.destroy(h)', 't.join(h)'),
            ('if handles[n]', 'if handles[0]'),
            ('bump(&counters[n])', 'bump(&counters[0])'),
            ('do t.join(h)', '{ t.join(h); break }'),
            ('t.join(h)', 't.join(handles[0])'),
            ('&counters[n], bump)', '&counters[n], bump, self_cleanup=true)'),
        ])

    def test_transitive_worker_effects(self):
        code = HISTOGRAM.replace('less :: proc', 'shared: int\nhidden :: proc() { shared += 1 }\nless :: proc')
        self.variants(code, [
            ('return a < b', 'hidden(); return a < b'),
            ('return a < b', 'return a < shared'),
            ('return items[1:]', 'hidden(); return items[1:]'),
            ('append(&xs, seed)', 'hidden(); append(&xs, seed)'),
            ('v := i+1', 'v := i+shared'),
            ('dst[x] = dst[x]+1', 'delete(dst^); dst[x] = dst[x]+1'),
            ('return items[1:]', 'copy := make([]int, 2); delete(copy); return copy[:]'),
            ('xs: Batch', '@static xs: Batch'),
        ])

    def test_ownership_partition(self):
        self.variants(HISTOGRAM, [
            ('rows[1:] do delete', 'rows[:] do delete'),
            ('rows[1:] do delete', 'rows[2:] do delete'),
            ('merged := rows[0]', 'merged := rows[1]'),
            ('rows[1:] { reduce', 'rows[:] { reduce'),
            ('for row in rows[1:] {', 'delete(merged); for row in rows[1:] {'),
            ('return merged', 'defer delete(merged); return merged'),
            ('return merged', 'delete(merged); return merged'),
            ('acc[key] =', 'delete(src); acc[key] ='),
            ('acc[key] =', 'alias := src; (alias)[key] = 1; acc[key] ='),
            ('dst[x] = dst[x]+1', 'dst[x], dst[x+1] = 1, 2'),
            ('delete(rows)', 'delete(handles)'),
            ('defer delete(total)', 'delete(total)'),
            ('fill(&rows[i], v)', 'fill(&rows[i], i)'),
        ])

    def test_caller_owns_the_transferred_table(self):
        self.reviewed_sdk()
        for cleanup, count in [('', 1), ('if count == 1 do return; defer delete(total)', 1),
                               ('defer delete(total)', 0), ('scoped', 0)]:
            with self.subTest(cleanup=cleanup):
                code = HISTOGRAM.replace('defer delete(total)', '' if cleanup == 'scoped' else cleanup)
                if cleanup == 'scoped':
                    code = code.replace('total :>', 'total ~:>')
                packet = self.packet(code, directory=True)
                m = packet['memory_safety']
                self.assertEqual(m['verdict'], 'safe', m)
                self.assertEqual(m['leaks'], {'definite': 0, 'unverified': count})
                notices = [e for e in packet['errors'] if e['code'] == 'thor/leak-unknown']
                self.assertEqual(len(notices), count)
                if count:
                    issue = notices[0]
                    self.assertIn('worker result map', issue['msgs'][0])
                    self.assertIn('compute(count)', code.splitlines()[issue['pos']['line']-1])

    def test_copied_arguments_and_aliases(self):
        # A fresh element is disjoint for every arity, independent of the
        # count or the name of the loop variable. A callback alias resolves
        # to a particular constant procedure.
        for extra in range(4):
            with self.subTest(copied=extra):
                params = ''.join(f', a{j}: int' for j in range(extra))
                args = ''.join(f', {j+1}' for j in range(extra))
                suffix = str(extra+1) if extra else ''
                code = (CELLS.replace('p: ^int', 'p: ^int'+params)
                        .replace('main ::', 'alias :: bump\nmain ::')
                        .replace('_poly_data(', '_poly_data'+suffix+'(')
                        .replace('&counters[n], bump', '&counters[n]'+args+', alias')
                        .replace('bump(&counters[n])', 'alias(&counters[n]'+args+')'))
                self.safe(code)
                self.rejected(code.replace('p^ += 1', 'free(p); p^ += 1'))

    def test_private_records_and_failure_without_fallback(self):
        record = (CELLS.replace('bump ::', 'Stats :: struct { attempts, hits: int }\nbump ::')
                  .replace('^int', '^Stats').replace('[]int', '[]Stats')
                  .replace('p^ += 1', 'p.attempts += 1')
                  .replace('if handles[n] == nil { bump(&counters[n]) }', '')
                  .replace('_ = counters[0]', '_ = counters[0].attempts'))
        # Skipping work on nil can be memory-safe. Completing all requested
        # work is a separate property, exercised by the runtime matrix below.
        self.safe(record)
        self.rejected(record.replace('attempts, hits: int', 'attempts: int, ptr: ^int'))

    def test_all_failure_subsets_run_each_job_once(self):
        code = CELLS.replace('main :: proc()', 'drive :: proc(mask: int)').replace(
            'handles[n] = t.create_and_start_with_poly_data(&counters[n], bump)',
            'if mask & (1 << uint(n)) == 0 { handles[n] = t.create_and_start_with_poly_data(&counters[n], bump) }'
        ).replace('_ = counters[0]', 'for x in counters { if x != 1 do panic("duplicate or missing job") }')
        self.source.write_text(code + '\nmain :: proc() { for subset in 0..<8 { drive(subset) } }\n')
        for flags in ([], ['-disable-assert'], ['-disable-assert', '-no-bounds-check', '-no-type-assert', '-o:speed']):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags, directory=True)
                self.assertEqual(run.returncode, 0, run.stderr)

    def test_failed_first_and_sibling_maps_merge_once(self):
        # A failed launch leaves its zero-initialized handle nil. Exercise
        # every combination including a synchronous accumulator and parallel
        # siblings, then read the result after the sibling cleanup has run.
        code = HISTOGRAM.split('N :: 4')[0].replace('import "core:fmt"', '')
        launch = 'handles[i] = t.create_and_start_with_poly_data2(&rows[i], v, fill)'
        self.assertEqual(code.count(launch), 1)
        code = code.replace('compute :: proc(count: int)', 'compute :: proc(count, mask: int)')
        code = code.replace(launch, 'if mask & (1 << uint(i)) == 0 { ' + launch + ' }')
        self.source.write_text(code + '''
main :: proc() {
    for mask in 0..<16 {
        histogram := compute(4, mask)
        defer delete(histogram)
        if len(histogram) != 2 || histogram[3] != 3 || histogram[4] != 1 {
            panic("incorrect merged result after partial launch")
        }
    }
}
''')
        for flags in ([], ['-disable-assert'], ['-disable-assert', '-no-bounds-check', '-no-type-assert', '-o:speed']):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags, directory=True)
                self.assertEqual(run.returncode, 0, run.stderr)

    def test_all_rows_reclaimed_and_borrowed_only_for_read(self):
        code = (HISTOGRAM.split('    merged :=')[0]
                .replace('compute :: proc(count: int) -> Counts', 'compute :: proc(count: int)')
                .replace('for row in rows[1:]', 'for row in rows') + '''
    for m in rows {
        for key, n in m { fmt.println(key, n) }
    }
}
main :: proc() { compute(10) }
''')
        self.variants(code, [
            ('for m in rows {', 'delete(rows); for m in rows {'),
            ('for m in rows {', 'for m in rows { delete(m)'),
            ('for m in rows {', 'for m in rows { other := m; other[1] = 10'),
            ('for row in rows do', 'for row in rows[1:] do'),
        ])

    def test_counterexample_after_join_and_configuration(self):
        self.safe(CELLS)
        # The same valid launch cannot cover later invalid caller code.
        self.rejected(CELLS.replace('_ = counters[0]', 'delete(counters); _ = counters[0]'))
        case = CELLS.replace('_ = counters[0]', 'xs := make([]int, 4); delete(xs); _ = xs[0]')
        packet = self.packet(case, directory=True)
        self.assertNotEqual(packet['memory_safety']['verdict'], 'safe')
        self.assertTrue(any(e['code'] == 'thor/lifetime' for e in packet['errors']))
        self.rejected(CELLS.replace('if h != nil do t.join(h)', 'if h != nil do t.join(h); break'))
        for flag in ('-no-bounds-check', '-disable-assert'):
            with self.subTest(flag=flag):
                self.source.write_text(CELLS)
                result = self.invoke('rust', 'vet', ['-json-errors', flag], directory=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(json.loads(result.stderr)['memory_safety']['verdict'], 'undetermined')

    def test_fixed_and_heap_partitions(self):
        self.reviewed_sdk()
        for fixed_handles, fixed_data, late in product((True, False), repeat=3):
            code = CELLS.replace('size :> 3', 'size :: 3')
            if fixed_handles:
                code = (code.replace('handles := make([]^t.Thread, size)', 'handles: [size]^t.Thread')
                        .replace('        delete(handles)\n', ''))
            if fixed_data:
                code = (code.replace('counters := make([]int, size)', 'counters: [size]int')
                        .replace('        delete(counters)\n', ''))
            if late:
                start = code.index('    defer {')
                launch = code.index('    for n in')
                end = code.index('    _ = counters')
                code = code[:start] + code[launch:end] + code[start:launch] + code[end:]
            with self.subTest(fixed_handles=fixed_handles, fixed_data=fixed_data, late=late):
                self.safe(code)
                self.rejected(code.replace('handles[n] =', 'handles[0] ='))

    def test_fixed_maps_still_own_their_contents(self):
        code = (HISTOGRAM.replace('rows := make([]Counts, count)', 'rows: [4]Counts')
                .replace('handles := make([]^t.Thread, count)', 'handles: [4]^t.Thread')
                .replace('0..<count', '0..<4').replace('        delete(rows)\n', '')
                .replace('        delete(handles)\n', ''))
        self.variants(code, [
            ('rows: [4]Counts', 'rows: [3]Counts'),
            ('rows[1:] do delete', 'rows[:] do delete'),
            ('merged := rows[0]', 'merged := rows[2]'),
            ('for row in rows[1:] do delete(row)', ''),
        ])
