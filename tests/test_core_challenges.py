"""Fresh controls for the two core rules and the evidence used to score them."""
from itertools import product
import json
from pathlib import Path
import subprocess
import unittest

from tests import test_rust_compiler as native
from verification.practical import checks as ch, disagreements as reg

# Expected numbers are assigned to the objects before either slot is bound.
# Intentionally distinct on both branches, even after projecting the prefix.
SEEDS = ((13, 79), (97, 23))
OWNERS = """package main
import "core:fmt"
Read :: fn([]int) -> int
end_value :: fn(xs: []int) -> int { xs[-1] }
apply :: fn(xs: []$T, cb: fn([]T) -> T) -> T { cb(xs) }
pick :: fn(left: bool, read: Read) -> []int {
    a := make([]int, 3)
    b := make([]int, 3)
    a[2], b[2] = LEFT, RIGHT
    p := a[1:]
    q := b[1:]
    if left {
        defer delete(b)
        a[0] = apply(q, read)
        return a
    }
    defer delete(a)
    b[0] = apply(p, read)
    return b
}
main :: proc() {
    one := pick(true, end_value)
    two := pick(false, end_value)
    defer delete(one)
    defer delete(two)
    fmt.println(one[0], one[2])
    fmt.println(two[0], two[2])
}
"""
READ = """package main
consume :: fn(v: []int) -> int { BODY }
main :: proc() {
    buf := make([]int, 5)
    saved := buf
    front := saved[1:4]
    inner := front[1:]
    ACTIONS
}
"""
DROP = 'delete(saved)'
USE = '_ = consume(inner)'
ACTIONS = {'live': (USE, DROP), 'released': (DROP, USE), 'leak': (USE,)}
BODIES = ('v[-2]', 'v[1]', 'len(v)', 'v[0] if false else 0', 'v[2]')


def read_case(body, timing):
    src = READ.replace('BODY', body).replace('ACTIONS', '\n    '.join(ACTIONS[timing]))
    # inner covers elements 2 and 3. Only two bodies access storage before
    # returning. Header-only and skipped reads still violate the entry contract.
    verdict = ('safe' if timing != 'released' else
               'unsafe' if body in BODIES[:2] else 'undetermined')
    return ch.Job(ch.Case(timing, 'nested', src, verdict=verdict,
                          lifetime=9 if timing=='released' else 0), 'vet','checked','normal')


def witness(job, result, path):
    ch.diagnostic(result, job, path)
    info = json.loads(result.stderr)['memory_safety']
    ch.require(info['leaks']==dict(definite=0, unverified=int(job.case.name=='leak')),
               'wrong leak accounting')
    if job.status == 'undetermined':
        ch.require(any('aliases released storage at call entry' in r['message']
                       for r in info['undetermined']), 'missing entry obligation')
    if job.status == 'unsafe':
        rows = info['trace'][-3:]
        expected = [DROP, job.case.source.split('{ ')[1].split(' }')[0], 'consume(inner)']
        source = job.case.source.encode()
        for row, text in zip(rows, expected, strict=True):
            pos = row['pos']
            ch.require(Path(pos['file']).resolve() == path and
                       source[pos['offset']:pos['end_offset']] == text.encode(),
                       'wrong trace span')


class FreshCore(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def test_nested_reads_and_decision_controls(self):
        for body, timing in product(BODIES, ACTIONS):
            job = read_case(body, timing)
            self.source.write_text(job.case.source)
            for history in ch.HISTORIES:
                with self.subTest(body=body, timing=timing, history=history):
                    result = self.invoke('rust', 'vet', ['--unverified','-json-errors'])
                    witness(job, result, self.source)
                    if history == 'warm':
                        self.alter(job, result)

    def alter(self, job, result):
        # Each edit is tested in isolation, including a correct verdict
        # accompanied by evidence for an unrelated source operation.
        def reject(label, edit, message):
            packet = json.loads(result.stderr)
            edit(packet['memory_safety'])
            bad = subprocess.CompletedProcess([], result.returncode, '', json.dumps(packet))
            with self.subTest(change=label), self.assertRaisesRegex(ValueError, message):
                witness(job, bad, self.source)
        reject('verdict',lambda i:i.update(verdict='safe' if job.status!='safe' else 'unsafe'),
               'wrong vet verdict')
        reject('leak',lambda i:i['leaks'].update(definite=1),'wrong leak accounting')
        if job.status=='unsafe':
            reject('missing read',lambda i:i['trace'].pop(-2),'trace')
            reject('moved read',lambda i:i['trace'][-2]['pos'].update(offset=0),'wrong trace span')
            reject('wrong use',lambda i:i['trace'][-1]['pos'].update(line=8),'missing release')
        if job.status=='undetermined':
            reject('irrelevant reason',lambda i:i.update(undetermined=[dict(message='unrelated')]),
                   'missing entry obligation')
            reject('missing reason',lambda i:i.update(undetermined=[]),'unexplained')

    def test_fn_selects_owner_and_reads_other_before_cleanup(self):
        for left,right in SEEDS:
            src = OWNERS.replace('LEFT',str(left)).replace('RIGHT',str(right))
            expected = (f'{right} {left}', f'{left} {right}')
            self.source.write_text(src)
            for flags in ((), ('-disable-assert',), native.UNCHECKED):
                for history in ch.HISTORIES:
                    with self.subTest(seed=left, flags=flags, history=history):
                        result = self.invoke('rust','run',flags)
                        self.assertEqual(result.returncode,0,result.stderr)
                        ch.check_output(result.stdout,expected)
                        for bad in (expected[::-1], expected[:1], expected*2, expected[1:]*2):
                            with self.assertRaisesRegex(ValueError, 'row '):
                                ch.check_output('\n'.join(bad)+'\n',expected)
            for lose, keep in (('a','b'),('b','a')):
                for replacement in ('delete('+lose+')','defer delete('+keep+')',''):
                    self.source.write_text(reg.replaced(src,'defer delete('+lose+')',replacement))
                    for command in ('build','vet'):
                        with self.subTest(seed=left, lose=lose, change=replacement, cmd=command):
                            result = self.invoke('rust',command,['-json-errors'])
                            self.assertEqual(result.returncode,1,result.stderr)
                            codes = {e.get('code') for e in json.loads(result.stderr)['errors']}
                            self.assertIn('thor/fn-safety' if replacement else 'thor/fn-owner-cleanup', codes)
