"""Compose job and storage lifetimes. Only accepted programs run."""
import itertools
import json
import os
from pathlib import Path
import subprocess
import unittest

from tests import test_worker_contracts as jobs
from tests.test_worker_composition import PROFILES

FIXTURES = Path(__file__).parent / 'worker_schedules'
PIPELINE = (FIXTURES / 'pipeline.thor').read_text()
SNAPSHOT = (FIXTURES / 'snapshot.thor').read_text()

INLINE = jobs.program("""
    out := reduce(7,3)
    if out[0]!=28 || out[1]!=7 {panic("lost row")}
    empty := reduce(0,4)
    if empty[0]!=0 || empty[1]!=0 {panic("unexpected row")}
""", """
Pair :: [2]int
Row :: struct { n: int, bins: Pair }
step :: proc(slot:^Pair,v:int) {
    slot[0] += v
    slot[1] += 1
}
fill :: proc(part:[]Row) {
    for &row in part { step(&row.bins,row.n) }
}
reduce :: proc(length,parts:int)->Pair {
    rows: [10]Row
    for i in 0..<length { rows[i].n=i+1 }
    w.partition(rows[:length],parts,fill)
    total: Pair
    for i in 0..<length {
        total[0]+=rows[i].bins[0]
        total[1]+=rows[i].bins[1]
    }
    return total
}
// This other call edge is outside main. The local partition's effects
// are independent of its caller, even when the worker count differs.
other :: proc(n:int)->Pair { return reduce(n,2) }
""")


class WorkerInteractions(unittest.TestCase):
    setUpClass = classmethod(jobs.base.RustCompilerTests.setUpClass.__func__)
    setUp = jobs.base.RustCompilerTests.setUp
    invoke = jobs.base.RustCompilerTests.invoke
    verify = jobs.WorkerContracts.verify
    clean = jobs.WorkerContracts.clean

    def test_nested_records_channels_and_defer(self):
        self.clean(PIPELINE)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                self.verify(PIPELINE, command='run', flags=flags)
        for before, after in (
            ('defer w.wait(job)', '_=job'),
            ('if p.stop', '_=p.left.data[0]; if p.stop'),
            ('defer w.wait(job)', 'defer w.wait(job); if p.stop {w.wait(job);return}'),
            ('result:=', '_=p.right[0]; result:='),
            ('result:=', 'delete(a); result:='),
            ('w.close(q)', 'w.close(q);delete(b)'),
            ('done:=', '_=result.left.data[0];done:='),
            ('done:=', 'w.cancel(ch,r);done:='),
            ('defer delete(done.right)', 'if stop { return }; defer delete(done.right)'),
            ('w.partition(p.right', 'w.partition(p.left.data'),
            ('Box(int){a}', 'Box(int){b}'),
            ('w.submit(q,p,outer)', 'j:=w.write(a,bump);w.submit(q,p,outer);w.wait(j)'),
        ):
            with self.subTest(change=after):
                self.assertEqual(PIPELINE.count(before), 1)
                self.verify(PIPELINE.replace(before, after), 'contract:', command='build')

    def test_concurrent_snapshot_updates_and_pins(self):
        self.clean(SNAPSHOT)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                self.verify(SNAPSHOT, command='run', flags=flags)
        for before, after in (
            ('w.wait(task)', 'snap.free_snapshot(p);w.wait(task)'),
            ('w.wait(task)', 'snap.replace_copy(wr,p);w.wait(task)'),
            ('w.wait(task)', 'defer w.wait(task)'),
            ('w.wait(task)', '_=p.rows[0];w.wait(task)'),
            ('wr:=w.lock', 'wr:=w.read_lock'),
            ('q:=snap.snapshot(g)', 'w.unlock(g);q:=snap.snapshot(g)'),
            ('w.release(c)', 'w.release(c);w.release(c)'),
            ('snap.free_snapshot(q)', 'delete(q.rows)'),
        ):
            with self.subTest(change=after):
                self.assertEqual(SNAPSHOT.count(before), 1)
                self.verify(SNAPSHOT.replace(before, after), 'contract:', command='check')

    def test_cleanup_order_on_early_exit(self):
        # Cleanup order is independent of which arm returns early and
        # which alias refers to the allocation. Wrong order must fail even
        # when just one path reaches the offending defer stack.
        for alias, early, good, first in itertools.product((False, True), repeat=4):
            owner = 'saved' if alias else 'xs'
            close = f'defer delete({owner})'
            wait = 'defer w.wait(job)'
            cleanup = f'{close};{wait}' if good else f'{wait};{close}'
            branch = 'if flag { return }' if early else 'if !flag { return }'
            arm = f'{cleanup};return'
            source = jobs.program('check(true);check(false)', jobs.BUMP + f"""
check :: proc(flag:bool) {{
    xs:=make([]int,1); saved:=xs
    job:=w.write(saved,bump)
    if {'flag' if first else '!flag'} {{ {arm} }}
    defer delete(xs)
    defer w.wait(job)
    {branch}
}}""")
            with self.subTest(alias=alias,early=early,good=good,first=first):
                self.verify(source, None if good else 'contract:')

    def test_inline_partition_family(self):
        # Inline array members, by-reference range variables, a helper with
        # a local pointer, a subslice and value-only return to the caller.
        self.clean(INLINE)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                self.verify(INLINE, command='run', flags=flags)
        self.source.write_text(INLINE)
        if os.name != 'nt':
            run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
            self.assertEqual(run.returncode, 0, run.stderr)
            incomplete = [e for e in json.loads(run.stderr)['errors']
                          if e.get('certainty') == 'unverified']
            self.assertEqual(incomplete, [])
            # A separate, uncalled callback has no such proof. Preserve it.
            unknown = 'independent :: proc(xs:[]int, cb:proc([]int)) { cb(xs) }'
            self.source.write_text(INLINE + unknown)
            run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
            self.assertEqual(run.returncode, 0, run.stderr)
            incomplete = [e for e in json.loads(run.stderr)['errors']
                          if e.get('certainty') == 'unverified']
            self.assertEqual([(e['code'], e['pos']['line']) for e in incomplete],
                             [('thor/lifetime-unknown', INLINE.count('\n')+1)])

        for before, after in (
            ('slot[0] += v', 'global += v'),
            ('slot[0] += v', 'escape = slot'),
            ('for &row in part', 'saved = part; for &row in part'),
            ('for &row in part', 'delete(part); for &row in part'),
            ('for &row in part', 'job:=w.write(part,fill); for &row in part'),
            ('n: int,', 'n: int, borrowed: []int,'),
            ('return total', 'saved = rows[:]; return total'),
            ('w.partition(rows', 'saved = rows[:]; w.partition(rows'),
        ):
            with self.subTest(change=after):
                self.assertEqual(INLINE.count(before), 1)
                bad = INLINE.replace(before, after) + '\nglobal: int\nescape: ^Pair\nsaved: []Row\n'
                for command in ('check', 'vet'):
                    self.verify(bad, 'contract:', command=command)

    def test_all_native_orders(self):
        source = FIXTURES / 'interleave.odin'
        out = self.root / ('orders.exe' if os.name == 'nt' else 'orders')
        for flags in PROFILES:
            with self.subTest(flags=flags):
                run = subprocess.run([os.environ.get('THOR_ODIN') or 'odin', 'run', source, '-file',
                                      '-collection:thor='+str(jobs.base.ROOT/'runtime'),
                                      '-out:'+str(out), '-thread-count:2', *flags],
                                     cwd=self.root, text=True, capture_output=True, timeout=90)
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
