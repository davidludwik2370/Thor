"""8.13b. Composition across file, phase, control, storage and call boundaries."""
import unittest

from tests import test_translation_places as places, test_rust_compiler as base
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tools import translation_assumptions as claims
from tools.check_vet_source import kernel


def cases():
    # The inner loop needs one final observation of its false condition.
    # No pending branch is allowed to run the outer deferred assignment.
    yield 'open CompositeTests'
    yield 'set_option maxHeartbeats 12000000'
    yield 'set_option maxRecDepth 40000'
    for count in (0, 1, 3):
        for loops in range(5):
            for depth in (0, 1, 2, 4):
                if depth == 0:
                    result = '(4,[],[7,8])'
                elif depth == 1 or loops <= count:
                    result = '(4,[],[11,8])'
                else:
                    result = '(0,[ThorInvokePilot.num 33],[61,8])'
                for native in ('false', 'true'):
                    yield (f'example : testLoop {count} {loops} {depth} {native} = '
                           f'{result} := by decide +kernel')
    for code in range(9):
        for released in (True, False):
            label = f'(ThorHelperEffects.failureCode {code})' if released else str(code)
            out = 1 if released and code == 4 else code
            trace = '[0]' if out == 4 else '[0,2,1]'
            yield (f'example : ThorHelperEffects.close (fun w => w ++ [1]) '
                   f'(ThorHelperEffects.close (fun w => w ++ [2]) '
                   f'(.leave {label} [0] : ThorHelperEffects.Step (List Nat) Nat)) = '
                   f'.leave {out} {trace} := by decide +kernel')


class Kernel(unittest.TestCase):
    def test_proof_dependencies(self):
        for root, dependencies in claims.COMPOSITION.items():
            groups = claims.ROOTS[root]
            binders = [dict(name=x,proposition=key in claims.PROPOSITIONS)
                       for key,group in groups.items() for x in group.split()]
            deps = {}
            for name in sorted(dependencies | {root}):
                deps.setdefault(name.split('.')[0],[]).append(name)
            row = dict(module=root.split('.')[0],binders=binders,dependencies=deps)
            claims.review(row,root,groups,set(deps))
            for name in sorted(dependencies):
                module = name.split('.')[0]
                changed = {**deps,module:[s for s in deps[module] if s != name]}
                with self.subTest(root=root,removed=name),self.assertRaisesRegex(ValueError,'missing composition'):
                    claims.review(dict(row,dependencies=changed),root,groups,set(deps))
    def test_composed_programs(self):
        main = base.ROOT/'tests/translation_composite.lean'
        with kernel(tuple(modules('ThorCompositeDelivery'))) as (lean, script):
            script.write_text(main.read_text(encoding='utf8')+'\n'+'\n'.join(cases())+'\n', encoding='utf8')
            lean(str(script))


LIB = '''package main
scale :: fn(x: int, k: int = 3) -> int { x*k }
start :: #run scale(7)
step :: proc(x: int) -> int { return x+1 }
twice :: proc(x: int) -> int { return 2*x }
choose :: proc(i: int) -> proc(int) -> int {
    if i == 1 { return twice }
    return step
}
'''
MAIN = '''package main
import "core:fmt"
events: int
mark :: proc(x: int) { events = events*10 + x }
work :: proc(a: []int) -> (answer: int) {
    defer mark(7)
    defer mark(6)
    for i in 0..<3 {
        defer mark(i+1)
        f := choose(i)
        a[-1], a[0] = f(a[0]), a[-1]
        if i == 1 { continue }
        answer += a[-1]
    }
    return
}
main :: proc() {
    a := [2]int{start, 5}
    answer :> work(a[:])
    line ~:= f"{answer} {a[0]} {a[1]} {events}"
    fmt.println(line)
}
'''


class Native(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    profile = places.Native.profile
    delivered = places.Native.delivered

    def test_stage_call_alias_loop_and_scope(self):
        self.source.write_text(MAIN, encoding='utf8')
        lib = self.source.parent/'lib.thor'
        for src, expected in ((LIB, '45 10 23 12367'), (LIB.replace('scale(7)', 'scale(4, 5)'),
                                                        '43 10 22 12367')):
            lib.write_text(src, encoding='utf8')
            for flags in MODES:
                with self.subTest(expected=expected, flags=flags):
                    cold, _ = self.delivered([*flags, '--no-cache'])
                    warm, _ = self.delivered(flags)
                    self.assertEqual(cold, warm)
                    actual, _ = self.profile('run', flags)
                    self.assertEqual(actual.strip(), expected)
