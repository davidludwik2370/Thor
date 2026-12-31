"""A helper gets a projection of the project's checked fn proofs."""
import unittest

from tests import test_project_build_contracts as base
from tests.test_project_ownership_transfers import SLOT
from tests.test_worker_contracts import READ

FACTORY = """
one :: fn(n: int) -> []int {
    xs := make([]int, 1)
    xs[0] = n
    return xs
}
choose :: fn(flag: bool) -> (saved: []int) {
    a := one(7)
    b := one(11)
    if flag { defer delete(a); saved = b; return }
    defer delete(b)
    saved = a
    return
}
"""
SEND = """
send :: proc(flag, accept: bool) -> int {
    row := choose(flag)
    slot: []int
    ok := put(&slot, row, accept)
    if ok { defer delete(slot); return slot[0] }
    else { defer delete(row); return row[0] }
}
"""
MAIN = """
main :: proc() {
    if send(true, true) != 11 || send(false, false) != 7 { panic("wrong row") }
}
"""
WORK = """
work :: proc(flag: bool) -> int {
    row := choose(flag)
    ticket := w.read(row, peek)
    w.wait(ticket)
    defer delete(row)
    return row[0]
}
"""


class StagedContracts(unittest.TestCase):
    setUpClass = classmethod(base.BuildContracts.setUpClass.__func__)
    setUp = base.BuildContracts.setUp
    invoke = base.BuildContracts.invoke
    verify = base.BuildContracts.verify

    def test_optional_evaluation_inside_owner_and_whole_project_recheck(self):
        src = 'package main\n' + SLOT + FACTORY + SEND + MAIN
        for policy in ('normal', 'required', 'aggressive'):
            with self.subTest(policy=policy):
                opts = ['--comptime='+policy]
                self.verify(src, command='run', flags=opts)
                self.verify(src.replace('return slot[0]', 'return row[0]'), 'live owner',
                            at='row[0] }\n    else', flags=opts)
                self.verify(src, command='run', flags=opts)

    def test_retained_contract_and_unrelated_runtime_alias(self):
        # The helper for STAGED needs put, but has no reason to emit choose.
        # In contrast, BOTH needs both the contract and the fn summary.
        extra = """
staged :: proc() -> int {
    data := make([]int, 1)
    data[0] = 13
    dst: []int
    if put(&dst, data, true) { defer delete(dst); return dst[0] }
    else { defer delete(data); return 0 }
}
STAGED :: #run staged()
BOTH :: #run send(true, true)
"""
        helpers = self.app/'helpers.thor'
        helpers.write_text('package main\n' + SLOT + FACTORY + 'alias :: put\n')
        src = 'package main\n' + SEND.replace('put(', 'alias(') + extra + MAIN.replace(
            'if send(', 'if STAGED != 13 || BOTH != 11 || send(')
        self.verify(src, command='run', directory=True)
        self.verify(src.replace('defer delete(slot)', 'defer delete(row)').replace(
            'BOTH :: #run send(true, true)', 'BOTH :: 11'), 'live whole owner',
            directory=True, at='delete(row); return slot')
        # The outer check still rejects a broken contract even in an unused proc.
        helpers.write_text('package main\n' + SLOT.replace('dst^ = data', 'delete(data)') + FACTORY)
        self.verify('package main\nVALUE :: #run 1+2\nmain :: proc(){_=VALUE}',
                    'contract:', directory=True)

    def test_workers_and_vet_keep_caller_checks(self):
        src = ('package main\nimport w "thor:workers"\n' + READ + '\n' + FACTORY + WORK +
               'main :: proc(){ if work(true) != 11 { panic("worker result") } }')
        self.verify(src, command='run')
        for command in ('check', 'vet'):
            with self.subTest(command=command):
                self.verify(src, command=command)
                bad = src.replace('w.wait(ticket)', 'row[0] = 3; w.wait(ticket)')
                self.verify(bad, 'contract:', command=command)

    def test_cache_rechecks_both_sides_in_all_build_modes(self):
        src = 'package main\n' + SLOT + FACTORY + SEND + MAIN
        for flags in ([], ['-disable-assert'], base.base.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(src, command='build', flags=flags)
                self.verify(src.replace('defer delete(slot)', 'defer delete(row)'),
                            'live whole owner', command='build', flags=flags)
                self.verify(src, command='run', flags=flags)
