"""Each checked fn result is a separate owner, even after a repeated return."""
import json
import unittest

from tests import test_project_build_contracts as base
from tests.test_project_ownership_transfers import SLOT

DUPLICATE = """
duplicate :: fn(x: int) -> ([]int, []int) {
    a := make([]int, 2)
    a[0] = x
    return a, a
}
"""
NAMED = """
duplicate :: fn(x: int) -> (left, right: []int) {
    a := make([]int, 2)
    a[0] = x
    left = a
    right = a
    return
}
"""
CALLER = """
use_pair :: proc(accept: bool) -> int {
    a, b := duplicate(7)
    hold := a
    view := hold[:]
    defer delete(b)
    b[0] = 19
    slot: []int
    ok := put(&slot, hold, accept)
    if ok {
        defer delete(slot)
        return slot[0] + b[0]
    }
    defer delete(a)
    return view[0] + b[0]
}
main :: proc() {
    x := use_pair(true)
    y := use_pair(false)
    if x != 26 || y != 26 { panic("wrong owners") }
}
"""
GENERIC = """
split :: fn(x: $T) -> (T, []T) {
    a := make([]T, 2)
    a[0] = x
    return x, a
}
"""
MIXED = """
main :: proc() {
    n, row := split(7)
    v: i32 = 17
    k, other := split(v)
    defer delete(other)
    slot: []int
    ok := put(&slot, row, true)
    if ok {
        defer delete(slot)
        if slot[0] != n || other[0] != k { panic("wrong binding") }
    } else { delete(row); panic("declined") }
}
"""


def program(producer=DUPLICATE, caller=CALLER):
    return 'package main\n' + SLOT + producer + caller


class DirectResults(unittest.TestCase):
    setUpClass = classmethod(base.BuildContracts.setUpClass.__func__)
    setUp = base.BuildContracts.setUp
    invoke = base.BuildContracts.invoke
    verify = base.BuildContracts.verify

    def test_grouped_unnamed_and_repeated_owners_in_every_profile(self):
        for producer in (DUPLICATE, NAMED):
            good = program(producer)
            for flags in ([], ['-disable-assert'], base.base.UNCHECKED):
                with self.subTest(named=producer == NAMED, flags=flags):
                    self.verify(good, command='run', flags=flags)
                    self.verify(good.replace('return slot[0]', 'return view[0]'),
                                'requires a live owner', command='build', flags=flags,
                                at='view[0] + b[0]\n    }')
                    self.verify(good, command='build', flags=flags)

    def test_both_results_transferred_independently(self):
        caller = """
route :: proc(first, second: bool) -> int {
    a, b := duplicate(7)
    b[0] = 19
    other := b
    left: []int
    right: []int
    x := 0
    y := 0
    if put(&left, a, first) {
        x = left[0]
        delete(left)
    } else {
        x = a[0]
        delete(a)
    }
    if put(&right, other, second) {
        y = right[0]
        delete(right)
    } else {
        y = b[0]
        delete(b)
    }
    return x + y
}
main :: proc() {
    options := [2]bool{false, true}
    for first in options {
        for second in options {
            v := route(first, second)
            if v != 26 { panic("wrong result") }
        }
    }
}
"""
        good = program(NAMED, caller)
        for flags in ([], ['-disable-assert'], base.base.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(good, command='run', flags=flags)
        for old, new in [('other := b', 'other := a'), ('y = right[0]', 'y = b[0]'),
                         ('delete(b)', 'delete(a)')]:
            with self.subTest(new=new):
                self.verify(good.replace(old, new), 'requires a live owner')

    def test_preexisting_defer_and_declined_destination(self):
        good = program()
        scheduled = good.replace('    defer delete(a)\n', '').replace(
            '    slot: []int', '    defer delete(hold)\n    slot: []int')
        self.verify(scheduled, 'live whole owner', at='delete(hold)')
        self.verify(good.replace('defer delete(a)', 'defer delete(slot)'),
                    'live whole owner', at='delete(slot)\n    return view')
        self.verify(good.replace('return view[0]', 'return slot[0]'),
                    'not known to contain an owner', at='slot[0] + b[0]\n}')

    def test_aliases_of_types_calls_and_storage(self):
        helpers = self.app/'factory.thor'
        helpers.write_text('package main\nRow :: []int\nRows :: Row\n' +
                           DUPLICATE.replace('[]int', 'Rows') + 'factory :: duplicate\n')
        good = program('', CALLER.replace('duplicate(7)', 'factory(7)'))
        self.verify(good, command='run', directory=True)
        for old, new, reason in (
            ('return slot[0]', 'return a[0]', 'requires a live owner'),
            ('return slot[0]', 'return hold[0]', 'requires a live owner'),
            ('delete(slot)', 'delete(hold)', 'requires a live whole owner'),
            ('delete(a)', 'delete(view)', 'requires a live whole owner'),
            ('&slot, hold', '&slot, view', 'transfer requires a live whole owner'),
            ('defer delete(b)', '', 'needs cleanup or transfer'),
            ('defer delete(b)', 'defer delete(b); defer delete(b)', 'live whole owner'),
        ):
            with self.subTest(new=new):
                self.verify(good.replace(old, new), reason, directory=True)

    def test_multiple_specializations_scalar_discard_and_owned_discard(self):
        good = program(GENERIC, MIXED)
        self.verify(good, command='run')
        ignored = good.replace('k, other', '_, other').replace('!= k', '!= 17')
        self.verify(ignored, command='run')
        self.verify(good.replace('k, other', 'k, _').replace('    defer delete(other)\n','')
                    .replace('other[0] != k', 'k != 17'), 'owned result cannot be discarded',
                    at='_ := split(v)')
        self.source.write_text(good.replace('return x, a', 'delete(a); return x, a'))
        result = self.invoke('rust', 'check', ['-json-errors'])
        self.assertEqual(result.returncode, 1, result.stderr)
        errors = json.loads(result.stderr)['errors']
        self.assertTrue(any(e.get('code') == 'thor/fn-safety' and 'cannot return result 2' in
                            e['msgs'][0] for e in errors), errors)

    def test_borrowed_input_must_be_live_on_every_call(self):
        clone = GENERIC.replace('x: $T', 'x: []$T').replace('= x\n', '= x[0]\n').replace(
            'return x, a', 'return x[0], a')
        good = program(clone, MIXED.replace('n, row := split(7)',
            'seed := make([]int, 2)\n    n, row := split(seed)').replace(
            'v: i32 = 17\n    k, other := split(v)', 'k, other := split(seed)\n    delete(seed)'))
        self.verify(good, command='run')
        stale = good.replace('k, other := split(seed)\n    delete(seed)',
                             'delete(seed)\n    k, other := split(seed)')
        self.verify(stale, 'requires a live owner', at='seed)\n    defer')

    def test_reassignment_takes_one_snapshot_and_preserves_live_obligations(self):
        vacant = 'a: []int\n    b: []int\n    a, b = duplicate(7)'
        good = program().replace('a, b := duplicate(7)', vacant)
        self.verify(good, command='run')
        for name in ('a', 'b'):
            prior = good.replace(f'    {name}: []int', f'    {name} := make([]int, 1)')
            self.verify(prior, 'lose a live owner', at=name + (', b' if name == 'a' else '') + ' = duplicate(7)')
            self.verify(prior.replace('a, b = duplicate', f'delete({name})\n    a, b = duplicate'),
                        command='check')
        self.verify(good.replace('a, b = duplicate', 'a, _ = duplicate'),
                    'owned result cannot be discarded', at='_ = duplicate(7)')

    def test_nonflat_alias_and_default_argument_remain_outside_summary(self):
        nested = """
Rows :: [][]int
duplicate :: fn(x: int) -> (Rows, []int) {
    rows := make(Rows, 1)
    rows[0] = make([]int, x)
    return rows, make([]int, 2)
}
"""
        call = CALLER.replace('a, b := duplicate(7)', 'rows, b := duplicate(7)\n    a := rows[0]')
        for text in (program(nested, call), program(DUPLICATE.replace('x: int', 'x: int = 3'))):
            self.verify(text, 'Cannot reuse this fn proof')

    def vet(self, text, *flags):
        self.source.write_text(text)
        run = self.invoke('rust', 'vet', ['--unverified', '-json-errors', *flags])
        self.assertEqual(run.returncode, 0, run.stderr)
        return json.loads(run.stderr)

    def test_vet_requires_all_results_and_all_caller_paths(self):
        for text in (program(), program(NAMED), program(GENERIC, MIXED)):
            for mode, flags in [('uncached', ['--no-cache']), ('cold', []), ('warm', [])]:
                with self.subTest(first=text.splitlines()[9], mode=mode):
                    packet = self.vet(text, *flags)
                    result = packet['memory_safety']
                    self.assertEqual(result['verdict'], 'safe', result)
                    self.assertEqual(result['leaks'], {'definite': 0, 'unverified': 0}, result)
                    self.assertEqual(result['cleanup_budget_stops'], 0)
                    self.assertFalse(any(e.get('certainty') == 'unverified'
                                         for e in packet['errors']), packet)
        # A completed producer proof cannot override vet's configuration guard.
        unchecked = self.vet(program(), '-no-bounds-check')['memory_safety']
        self.assertEqual(unchecked['verdict'], 'undetermined', unchecked)
        self.assertTrue(any('-no-bounds-check' in gap['message']
                            for gap in unchecked['undetermined']), unchecked)
        for old, new, error in [
            ('return slot[0]', 'return view[0]', 'requires a live owner'),
            ('defer delete(b)', '', 'needs cleanup or transfer'),
        ]:
            self.verify(program().replace(old, new), error, command='vet')

    def test_vet_does_not_hide_a_separate_leak_or_stale_copy(self):
        # Outside the contracted caller, an unchecked use of an ordinary
        # shallow copy must remain visible even when its sibling is valid.
        for body, code in [
            ('a,b := duplicate(7); delete(a); _ = b[0]', 'thor/leak-unknown'),
            ('a,b := duplicate(7); c := a; delete(a); _ = c[0]; delete(b)', 'thor/lifetime'),
        ]:
            packet = self.vet(program(caller='main :: proc() { ' + body + ' }\n'))
            self.assertIn(code, [e.get('code') for e in packet['errors']], packet)
            if code == 'thor/lifetime':
                self.assertNotEqual(packet['memory_safety']['verdict'], 'safe', packet)
        orphan = program().replace('x := use_pair(true)',
            'orphan := make([]int, 1)\n    _ = orphan[0]\n    x := use_pair(true)')
        packet = self.vet(orphan)
        line = next(i for i, s in enumerate(orphan.splitlines(), 1) if 'orphan :=' in s)
        self.assertIn(('thor/leak-unknown', line),
                      [(e.get('code'), e['pos']['line']) for e in packet['errors']], packet)

    def test_generic_summary_does_not_cross_result_shapes(self):
        # The same body has a checked []int result and a [][]int result.
        # Neither call order may give the nested instance a flat summary.
        producer = """
allocate :: fn(x: $T) -> ([]T, int) {
    xs := make([]T, 1)
    return xs, 1
}
"""
        scalar = 'a, n := allocate(1)'
        nested = 'rows, m := allocate(input)'
        for first, second in ((scalar, nested), (nested, scalar)):
            caller = f"""
main :: proc() {{
    input := make([]int, 1)
    {first}
    {second}
    defer delete(input)
    defer delete(rows)
    slot: []int
    if put(&slot, a, n == m) {{ delete(slot) }} else {{ delete(a) }}
}}
"""
            with self.subTest(first=first):
                self.verify(program(producer, caller), 'Cannot reuse this fn proof',
                            at='allocate(input)')
