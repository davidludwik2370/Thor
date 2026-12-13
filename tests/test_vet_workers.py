"""Joined-worker contracts. Invalid variants are analyzed, never executed."""
import json
from itertools import product
from pathlib import Path
import unittest

from tests import test_vet_more_contracts as contracts


POOL = '''package main
import t "core:thread"
Row :: struct { count, total: int }
work :: proc(job: t.Task) {
    r :> (^Row)(job.data)
    total := 0
    for i in 0..<r.count { total += i }
    r.total = total
}
main :: proc() {
    count := 3
    rows := make([]Row, count)
    defer delete(rows)
    pool: t.Pool
    t.pool_init(&pool, context.allocator, count)
    defer t.pool_destroy(&pool)
    t.pool_start(&pool)
    for &row, i in rows {
        row.count = count
        if i < count do row.count += 1
        t.pool_add_task(&pool, context.allocator, work, &row)
    }
    t.pool_finish(&pool)
    sum := 0
    for row in rows { sum += row.total }
}
'''

MAPS = '''package main
import t "core:thread"
Key :: struct { a, b: int, flag: bool }
Counts :: struct { good, bad: int }
Results :: map[Key]Counts
work :: proc(job: t.Task) {
    table :> (^Results)(job.data)
    key := Key{2, 1, true}
    current := table[key]
    current.good += 1
    table[key] = current
}
main :: proc() {
    count := 3
    rows := make([]Results, count)
    defer delete(rows)
    defer for m in rows do delete(m)
    pool: t.Pool
    t.pool_init(&pool, context.allocator, count)
    defer t.pool_destroy(&pool)
    t.pool_start(&pool)
    for &row in rows {
        t.pool_add_task(&pool, context.allocator, work, &row)
    }
    t.pool_finish(&pool)
    merged: Results
    defer delete(merged)
    for row in rows {
        for key, item in row {
            val := merged[key]
            val.good += item.good
            merged[key] = val
        }
    }
}
'''

JOBS = '''package main
import b "thor:basic"
Job :: struct { v: int, cell: ^int }
put :: proc(v: $T, cell: ^T) { cell^ = v }
main :: proc() {
    a: [2]int
    b0: [2]int
    jobs := []Job{{4, &a[0]}, {8, &a[1]}, {16, &b0[0]}}
    b.pmap(jobs, put)
    _ = a[0]
}
'''

BATCH = '''package main
import "core:math/rand"
import "core:sys/info"
import "core:fmt"
import * "thor:basic"
Bag :: [dynamic; 8]int
Pack :: Bag
fill :: proc(bag: ^Pack) {
    clear(bag)
    for i in 0..<8 { append(bag, i) }
    rand.shuffle(bag[:])
}
choose :: fn(x: int) -> (value: int, good: bool) {
    return x + 1, x > 0
}
game :: proc() -> bool {
    items: Pack
    fill(&items)
    value := pop(&items)
    n, ok := choose(value)
    return ok && n > 0
}
play :: proc(rounds: int) -> (total: int) {
    for _ in 0..<rounds {
        if game() do total += 1
    }
    return
}
main :: proc() {
    _, count :> info.cpu_core_count() or_else panic("missing count")
    sizes ~:> [1_000 / count for _ in 0..<count]
    wins ~:> pmap(sizes, play)
    rate :> f64(sum(wins)) / 1_000
    fmt.printfln("%.4f%%", rate*100)
}
'''


class Workers(unittest.TestCase):
    setUpClass = classmethod(contracts.EntryContracts.setUpClass.__func__)
    setUp = contracts.EntryContracts.setUp
    invoke = contracts.EntryContracts.invoke
    reviewed_sdk = contracts.EntryContracts.reviewed_sdk
    packet = contracts.EntryContracts.packet

    def verdict(self, code):
        packet = self.packet(code, directory=True)
        self.assertEqual(packet['error_count'], 0, packet['errors'][:1])
        return packet['memory_safety']

    def safe(self, code):
        self.reviewed_sdk()
        m = self.verdict(code)
        self.assertEqual(m['verdict'], 'safe', m['undetermined'][:2])

    def rejected(self, code):
        m = self.verdict(code)
        self.assertIn(m['verdict'], ['unsafe', 'undetermined'], m)

    def variants(self, code, changes):
        self.safe(code)
        for before, after in changes:
            with self.subTest(change=after):
                self.assertEqual(code.count(before), 1)
                self.rejected(code.replace(before, after))

    def test_bounded_pointer_jobs(self):
        # Each cell has two spellings. Ordered pairs cover both alias
        # directions, repeated indices and all 24 independent pairs.
        self.reviewed_sdk()
        for a, b in product(range(-3, 3), repeat=2):
            with self.subTest(a=a, b=b):
                result = self.verdict(f'''package main
import p "thor:basic"
increment :: proc(cell: ^int) {{ cell^ += 1 }}
main :: proc() {{
    cells: [3]int
    p.pmap([]^int{{&cells[{a}],&cells[{b}]}}, increment)
}}
''')
                self.assertEqual(result['verdict'] == 'safe', a % 3 != b % 3, result)

    def test_destination_identity(self):
        self.variants(JOBS, [
            ('&b0[0]', '&a[0]'),
            ('&a[1]', '&a[-2]'),
        ])
        self.rejected(JOBS.replace('jobs :=', 'k := 0; jobs :=').replace('&a[1]', '&a[k]'))
        self.rejected(JOBS.replace('b.pmap', 'jobs[1] = jobs[0]; b.pmap'))

    def test_runtime_target(self):
        source = '''package main
import b "thor:basic"
twice :: proc(x: $T) -> T { return x+x }
other :: proc(x: int) -> int { return 0 }
main :: proc() {
    f: proc(int)->int = twice
    results ~:= b.pmap([]int{1,2}, f, workers=2)
    _ = results[0]
}
'''
        self.variants(source, [
            ('results ~:=', 'f = other; results ~:='),
            ('results ~:=', 'f = nil; results ~:='),
        ])

    def test_inline_worker_and_tuple(self):
        self.safe(BATCH)
        self.rejected(BATCH.replace('game ::', 'shared: int\ngame ::')
                      .replace('fill(&items)', 'fill(&items); shared += 1'))
        self.rejected(BATCH.replace('fill ::', 'shared: int\nfill ::')
                      .replace('clear(bag)', 'shared += 1; clear(bag)'))
        self.rejected(BATCH.replace('items: Pack', 'items: Pack; data := make([]int, 1); delete(data)')
                      .replace('choose(value)', 'choose(data[0])'))

    def test_configuration(self):
        self.safe(BATCH)
        for flag in ('-disable-assert', '-no-bounds-check'):
            with self.subTest(flag=flag):
                run = self.invoke('rust', 'vet', [flag, '--unverified', '-json-errors'], directory=True)
                self.assertEqual(run.returncode, 0, run.stderr)
                report = json.loads(run.stderr)['memory_safety']
                self.assertEqual(report['verdict'], 'undetermined', report)

    def test_pool_phases_and_rows(self):
        self.variants(POOL, [
            ('t.pool_finish(&pool)', ''),
            ('t.pool_finish(&pool)', 'for r in rows { _ = r.total }; t.pool_finish(&pool)'),
            ('t.pool_finish(&pool)', 'delete(rows); t.pool_finish(&pool)'),
            ('t.pool_finish(&pool)', 't.pool_destroy(&pool)'),
            ('defer t.pool_destroy(&pool)', ''),
            ('t.pool_start(&pool)', ''),
            ('work, &row)', 'work, &rows[0])'),
            ('work, &row)', 'work, &row); row.total += 1'),
            ('work, &row)', 'work, &row); t.pool_add_task(&pool, context.allocator, work, &row)'),
            ('row.count = count', 'rows[0].count = count'),
            ('row.count = count', 'if i == 1 do continue; row.count = count'),
        ])

    def test_static_locals_are_shared_even_in_nested_helpers(self):
        self.reviewed_sdk()
        self.rejected(POOL.replace('total := 0', '@static total := 0'))
        self.rejected(BATCH.replace('    items: Pack',
                                    '    @static counter := 0\n    counter += 1\n    items: Pack'))

    def test_pool_payload_and_effects(self):
        other = POOL.replace('work ::', 'Extra :: struct {count, total, extra: int}\nwork ::')
        self.rejected(other.replace('(^Row)', '(^Extra)'))
        self.rejected(POOL.replace('work ::', 'shared: int\nwork ::')
                      .replace('r.total = total', 'shared = total'))
        self.rejected(POOL.replace('r.total = total', 'free(r)'))
        self.rejected(POOL.replace('count, total: int', 'count, total: int, reference: ^int'))

    def test_map_worker_ownership(self):
        self.variants(MAPS, [
            ('work, &row)', 'work, &rows[0])'),
            ('for row in rows {', 'for row in rows { delete(row)'),
            ('table[key] = current', 'delete(table^)'),
            ('table[key] = current', 'dup := table^; dup[key] = current'),
            ('defer delete(rows)\n    defer for m in rows do delete(m)',
             'defer for m in rows do delete(m)\n    defer delete(rows)'),
            ('defer for m in rows do delete(m)',
             'defer for m in rows do delete(m)\n    defer for n in rows do delete(n)'),
            ('good, bad: int', 'good, bad: int, data: []int'),
        ])

    def test_static_records_have_no_dynamic_initializer(self):
        self.safe('''package main
Mode :: enum { first, second }
Record :: struct { name: string, mode: Mode }
TABLE :: []Record{{"one", .first}, {"two", .second}}
main :: proc() {}
''')

    def test_worker_summary_is_specific_to_the_payload(self):
        # A successful first dispatch must not certify another payload of
        # the same byte size or a shorter record with the same address type.
        first = POOL[POOL.index('    rows :='):POOL.index('    sum :=')]
        second = first.replace('rows', 'other').replace('pool:', 'another:').replace('&pool', '&another')
        combined = POOL.replace('    sum :=', second + '    sum :=')
        self.safe(combined)
        self.rejected(combined.replace('work ::', 'Short :: struct { count: int }\nwork ::')
                      .replace('other := make([]Row', 'other := make([]Short'))

    def test_worker_fields_are_guards_on_each_dispatch(self):
        self.safe(JOBS.replace('&a[1]', '&a[-1]'))
        self.rejected(JOBS.replace('&a[1]', '&a[2-2]'))
        self.rejected(JOBS.replace('put ::', 'sink: ^int\nput ::')
                      .replace('cell^ = v', 'sink = cell; cell^ = v'))

    def test_opaque_format_and_stale_caller_remain_unverified(self):
        self.variants(BATCH, [
            ('%.4f%%', '%.*f%%'),
            ('%.4f%%', '%.4f %d'),
            ('rate*100', 'rate*100, 10'),
        ])
        self.rejected(BATCH.replace('wins ~:>', 'wins :=')
                      .replace('rate :>', 'delete(wins); rate :>'))

    def test_only_the_default_shuffle_generator_has_a_worker_contract(self):
        self.rejected(BATCH.replace('rand.shuffle(bag[:])', 'rand.shuffle(bag[:], context.random_generator)'))

    def test_static_rows_do_not_allow_runtime_producers(self):
        self.rejected('''package main
Entry :: struct { label: string }
make_name :: proc "contextless" () -> string { return "label" }
TABLE := []Entry{{make_name()}}
main :: proc() {}
''')

    def test_callback_cleanup_is_independent_of_result_cleanup(self):
        self.reviewed_sdk()
        text = (Path(__file__).parents[1] / 'examples/parallel/demo.thor').read_text()
        clean = self.packet(text, directory=True)
        self.assertEqual(clean['memory_safety']['verdict'], 'safe', clean['memory_safety'])
        self.assertEqual(clean['memory_safety']['leaks'], {'definite': 0, 'unverified': 0})
        self.assertNotIn('_proof_sites', str(clean))
        self.assertEqual(text.count('defer delete(selected)'), 1)
        missing = self.packet(text.replace('defer delete(selected)', ''), directory=True)
        leaks = [e for e in missing['errors'] if e['code'] in ('thor/leak', 'thor/leak-unknown')]
        self.assertTrue(leaks)
        self.assertTrue(any('cleanup' in e['msgs'][0] and 'callback allocation' not in e['msgs'][0]
                            for e in leaks), leaks)
        changed = self.packet(text.replace('selected :=', 'callback = nil; selected :='), directory=True)
        self.assertNotEqual(changed['memory_safety']['verdict'], 'safe')
        self.assertTrue(any('callback allocation' in e['msgs'][0] for e in changed['errors']))
