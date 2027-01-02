"""Stage 1. Check branch outcomes, cleanup and execution independently of the formal grid."""
import json
import unittest

from tests import test_rust_compiler as base
from verification.practical import branch_cases as gen


# An early transfer must unwind only scopes that were actually entered.
# Any extra selector evaluation, skipped post or reordered defer changes the digit trace.
ORDER = """package main
mark :: proc(t: ^int, n: int) { t^ = 10*t^ + n }
guard :: proc(t: ^int) -> bool { mark(t, 9); return true }
probe :: proc(p: bool) -> (int, bool) { return 7, p }
take :: proc(t: ^int, p: bool) -> (value: int, ok: bool) {
    defer mark(t, 4)
    {
        defer mark(t, 3)
        mark(t, 1)
        v := probe(p) or_return
        mark(t, 2)
        return v, true
    }
}
main :: proc() {
    t := 0
    switch {
    case true:
        defer mark(&t, 2)
        mark(&t, 1)
        fallthrough
    case guard(&t):
        defer mark(&t, 4)
        mark(&t, 3)
        fallthrough
    case:
        mark(&t, 5)
    }
    if t != 12345 { panic("fallthrough order") }
    t = 0
    outer: for i := 0; i < 2; i += 1 {
        defer mark(&t, 4)
        for j in 0..<2 {
            defer mark(&t, 3)
            if i == 0 { mark(&t, 1); continue outer }
            mark(&t, 2)
            break outer
        }
        mark(&t, 9)
    }
    if t != 134234 { panic("outer loop order") }
    t = 0
    _, no := take(&t, false)
    if no || t != 134 { panic("or_return failure") }
    t = 0
    value, ok := take(&t, true)
    if !ok || value != 7 || t != 1234 { panic("or_return success") }
}
"""


class BranchCompilerTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def test_native_owners_and_scope_order(self):
        for source, label in ((gen.native_program(), 'owners'), (ORDER, 'order')):
            self.source.write_text(source, newline='')
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(label=label, flags=flags):
                    result = self.invoke('rust', flags=flags)
                    self.assertEqual(result.returncode, 0, result.stderr[:1400])

    def check_vet(self, source, code):
        self.source.write_text(source, newline='')
        result = self.invoke('rust', 'vet', flags=['-json-errors', '--unverified', '--vet=lifetime,leak'])
        self.assertEqual(result.returncode, code, result.stderr[:1000])
        packet = json.loads(result.stderr)
        report = packet['memory_safety']
        self.assertEqual(report['verdict'], 'safe' if code == 0 else 'unsafe')
        if not code:
            self.assertEqual(packet['errors'], [])
            self.assertEqual(report['leaks'], {'definite': 0, 'unverified': 0})
        return report

    def test_fallthrough_avoids_spurious_exit_and_leak(self):
        for late in (True, False):
            trial = gen.Trial('fall', True, late, 0)
            self.check_vet(trial.program(), 0)

    def test_switch_body_chains_skip_unmatched_selectors(self):
        for tag in (0, 2, 3):
            code = f"""package main
main :: proc() {{
    xs := make([]int,1)
    switch {tag} {{
    case 0: fallthrough
    // next arm is selected without testing 2
    case 2: fallthrough
    case: delete(xs)
    }}
"""
            self.check_vet(code+'}\n', 0)
            report = self.check_vet(code+'    _ = xs[0]\n}\n', 3)
            self.assertEqual(report['trace'][-1]['pos']['offset'], len(code)+8)

    def test_deferred_release_precedes_next_body(self):
        for op in ('_ = xs[0]', 'delete(xs)'):
            source = '''package main
main :: proc() {
    xs := make([]int,1)
    switch 0 {
    case 0: defer delete(xs); fallthrough
    case 2: ''' + op + '''
    case: delete(xs)
    }
}
'''
            report = self.check_vet(source, 3)
            positions = [e['pos']['offset'] for e in report['trace']]
            self.assertEqual(positions[-2], source.index('defer delete('))
            expected = source.index('case 2: ') + len('case 2: ') + (4 if op.startswith('_') else 0)
            self.assertEqual(positions[-1], expected)

    def test_next_selector_skipped_only_for_fallthrough(self):
        # The selector has an observable effect. When taken directly it
        # frees the storage, and the following read must be diagnosed.
        source = """package main
discard :: proc(xs: []int) -> int { delete(xs); return 2 }
main :: proc() {
    xs := make([]int, 1)
    switch 0 {
    case 0: fallthrough
    case discard(xs): _ = xs[0]; delete(xs)
    case:
    }
}
"""
        self.check_vet(source, 0)
        direct = source.replace('switch 0', 'switch 2')
        report = self.check_vet(direct, 3)
        self.assertEqual(report['trace'][-1]['pos']['offset'], direct.index('xs[0]'))

    def test_nested_arm_targets_and_outer_continuation(self):
        source = """package main
main :: proc() {
    xs := make([]int, 1)
    switch 1 {
    case 1:
        switch 0 {
        case 0: fallthrough
        case 1: break
        case:
        }
        fallthrough
    case 2: delete(xs); return
    case: delete(xs); return
    }
}
"""
        self.check_vet(source, 0)
        changed = source.replace('case 2: delete(xs);', 'case 2: delete(xs); _ = xs[0];')
        report = self.check_vet(changed, 3)
        self.assertEqual(report['trace'][-1]['pos']['offset'], changed.index('xs[0]'))

    def test_continue_after_fallthrough_still_targets_loop(self):
        source = """package main
main :: proc() {
    xs := make([]int, 1)
    for i in 0..<2 {
        switch i {
        case 0: fallthrough
        case 1: continue
        case: continue
        }
        delete(xs)
    }
    delete(xs)
}
"""
        self.check_vet(source, 0)
        changed = source.replace('case 1: continue', 'case 1: break')
        self.check_vet(changed, 3)


def synthetic_branches():
    """Exercise the release reader in isolation without building a second compiler."""
    from verification.practical import branch_replay as replay
    for t in replay.schedule():
        if isinstance(t, gen.Boundary):
            yield replay.boundary(t)
            continue
        build, vet, exits, cleanups = replay.planned(t)
        sha = replay.digest(t.program().encode())
        passes = [[['analysis', bool(i), [sha]], *cleanups, *exits]
                  for i in range(1 if t.fault else 2)]
        yield json.loads(json.dumps([t.name, build, vet, passes]))


class BranchEvidenceTests(unittest.TestCase):
    def test_complete_inventory_and_controls(self):
        from verification.practical import branch_replay as replay
        result = replay.audit(synthetic_branches())
        self.assertEqual(result['programs'], 342)
        self.assertEqual(result['counts'], dict(accepted=51, analysis=390, cleanup=1156,
            exit=1162, stop=4, **{'thor/fn-owner-cleanup': 146, 'thor/fn-safety': 145}))
        self.assertEqual(len(result['refused']), 17)
        self.assertEqual(len(list(gen.cases())), 336)
        program = gen.native_program()
        self.assertEqual(program.count('x := pick_'), 192)
        self.assertEqual(program.count(':: fn('), 48)
        for trial in gen.cases():
            if trial.fault:
                self.assertNotIn(trial.name+'/', program)

    def test_reject_changed_inputs_verdict_status_and_wrong_stop(self):
        from verification.practical import branch_replay as replay
        from copy import deepcopy
        from unittest.mock import patch
        rows = list(synthetic_branches())
        with patch.dict(gen.ROUTES, {'extra': '0000'}), self.assertRaises(ValueError):
            replay.schedule()
        for altered in (rows[:-1], rows+[rows[-1]], rows[1:2]+rows):
            with self.assertRaises(ValueError):
                replay.audit(altered)
        for trial, original in zip(replay.schedule(), rows, strict=True):
            if trial.name not in ('named-00-0', 'continue-10-3', 'stop-deferred', 'propagate-lost'):
                continue
            for field in ('build', 'vet', 'site', 'pass'):
                changed = deepcopy(original)
                if field == 'build':
                    changed[1] = [3]
                elif field == 'vet':
                    changed[2] = [0, 'undetermined', []]
                elif field == 'site':
                    changed[3][0][1][1] += 1
                else:
                    changed[3].pop()
                with self.subTest(case=trial.name, field=field), self.assertRaises(ValueError):
                    replay.validate(trial, changed)
