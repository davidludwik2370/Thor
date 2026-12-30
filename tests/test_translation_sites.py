"""Cross-check checked Thor, its actual Odin, the Lean pairs and execution."""
from dataclasses import replace
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import unittest

from tests import test_rust_compiler as base
from tools import verify_translation as verify
from tools.translation_sites import Mismatch, Outside, PREFIX


EFFECTS = '''package main
import "core:fmt"

C :: 3 in 1..<4
trace: int
mark :: proc(id, x: int) -> int { trace = trace*10+id; return x }
buffer :: proc(s: []int) -> []int { trace = trace*10+1; return s }
choose :: proc(s: []int, i: int) -> int {
    defer _ = mark(9, 0)
    switch mark(1,i) {
    case < mark(2,-3): return mark(3,0)
    case -2, >= mark(4,0): return s[mark(5,-1)]
    case: return s[mark(6,i)]
    }
}
test :: proc(flag: bool) {
    trace = 0
    if flag && mark(1,0) not_in mark(2,1)..=mark(3,2) { _ = mark(4,0) }
    fmt.println(trace)
}
main :: proc() {
    a := [4]int{11,22,33,44}
    s := a[:]
    test(false)
    test(true)
    trace = 0
    w := buffer(s)[mark(2,-3):mark(3,-1)]
    fmt.println(trace, w)
    trace = 0
    s[mark(1,-1)] = 55
    p := &s[-1]
    fmt.println(trace, p^, a[-1])
    i := -2
    a[i] = 66
    fmt.println(s[i], a[i], s[:i], a[-1:])
    trace = 0
    x := switch mark(1,i) { case < mark(2,-4): 10; case: 22; case >= mark(3,-2), > mark(4,8): 99 }
    fmt.println(trace,x,C)
    trace = 0
    ok := s[mark(1,-1)] in mark(2,55)..=mark(3,55)
    fmt.println(trace,ok)
    if i in -4..<0 && s[i] > 0 { fmt.println(s[i]) }
    for n in -4..<1 {
        trace = 0
        r := choose(s,n)
        fmt.println(trace,r)
    }
}
'''

EXPECTED = """0
1234
123 [22, 33]
1 55 55
66 66 [11, 22] [55]
123 99 true
123 true
66
1239 0
12469 22
1259 55
12469 55
12459 55"""

NESTED = '''package main
import "core:fmt"
f :: proc(x:int) -> int { return x }
classify :: proc(n:int) -> int {
    return switch n { case < 0: -1; case <= 10: 1; case != 20: 2; case: 3 }
}
main :: proc() {
    a := [4]int{1,2,3,4}
    i := -2
    s := a[-3:]
    r := switch i {case < 0: s[i]; case > 4: s[-1]; case: 0}
    y := switch i {case != 0: f(3); case: f(4)}
    z := s[-1] in (2..=4)
    t := s[-1] not_in 4..<4
    fmt.println(r,y,z,t,classify(i),classify(0),classify(11),classify(20))
}
'''

SNAPSHOT = '''package main
import "core:fmt"
rebind :: proc(src: ^[]int, other: []int) -> int {
    src^[0] = 77
    src^ = other
    return -2
}
trial :: proc(a, b: []int) {
    s := a[:]
    r := s[rebind(&s,b):]
    fmt.println(r,s)
    s = a
    s[rebind(&s,b)] = 99
    fmt.println(s,a)
    s = a
    fmt.println(s[rebind(&s,b)],a)
}
main :: proc() {
    a := [2]int{1,2}
    b := [3]int{3,4,5}
    trial(a[:],b[:])
    i: i128 = -2
    j: u128 = 2
    fmt.println(a[i],a[i:j])
}
'''

MATRIX = '''package main
import "core:fmt"
evaluate :: proc(s: []int, i,j: int) {
    x := i in -2..<j
    y := i not_in -2..=j
    z := i in -2..j
    which := switch i {case < j: -1; case > j: 1; case: 0}
    matches := 0
    switch i {case < j: matches += 1}
    switch i {case <= j: matches += 2}
    switch i {case > j: matches += 4}
    switch i {case >= j: matches += 8}
    switch i {case != j: matches += 16}
    fmt.println(x,y,z,which,matches)
    if i in -3..<3 { fmt.println(s[i]) }
    li, rj := i, j
    if li < 0 { li += 3 }
    if rj < 0 { rj += 3 }
    if li <= rj {
        fmt.println(s[i:j])
    }
    fmt.println(s[i:], s[:j])
}
main :: proc() {
    a := [3]int{5,7,8}
    for i in -3..=3 { for j in -3..=3 { evaluate(a[:],i,j) } }
}
'''


def reference():
    data = [5, 7, 8]
    for i, j in itertools.product(range(-3, 4), repeat=2):
        bits = 19 if i < j else 28 if i > j else 10
        yield f'{-2 <= i < j} {not -2 <= i <= j} {-2 <= i < j} {(i>j)-(i<j)} {bits}'.lower()
        if i < 3:
            yield str(data[i])
        if (i + 3 if i < 0 else i) <= (j + 3 if j < 0 else j):
            yield str(data[i:j])
        yield f'{data[i:]} {data[:j]}'


class Translation(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def unit(self, source):
        self.source.write_bytes(source.encode())
        return verify.extract(base.RUST.resolve(), self.source)

    def exercise(self, program, expected):
        unit = self.unit(program)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), expected)
        pairs = unit.read()
        self.assertTrue(pairs)
        return pairs

    def test_order_guards_cleanup_and_address(self):
        pairs = self.exercise(EFFECTS, EXPECTED)
        self.assertEqual(
            {p.rule for p in pairs}, {'index-sequence', 'index-view', 'expr-interval', 'switch-compare', 'eval-defer'}
        )

    def test_nested_witness_and_selection(self):
        self.exercise(NESTED, '3 3 true true -1 1 2 3')

    def test_snapshot_rebinding_and_wide_bounds(self):
        self.exercise(SNAPSHOT, '[77, 2] [3, 4, 5]\n[3, 4, 5] [99, 2]\n77 [77, 2]\n77 [77, 2]')

    def test_all_endpoint_combinations(self):
        self.exercise(MATRIX, '\n'.join(reference()))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_related_operands(self):
        pairs = self.unit(EFFECTS).read() + self.unit(MATRIX).read()
        script = verify.replay_script(pairs)
        expected = [p for p in pairs if p.model == 'ThorTranslation']
        self.assertTrue(expected)
        self.assertEqual(script.count('validated_sim h'), len(expected))
        # Both executions can introduce private scalar locals. Their observable
        # views must still agree, even if they point at the same allocation.
        script += '''
open ThorSemantics
def loanWorld (base size : Nat) (w : Bool) : World :=
  { heap := { slots := [(4,⟨0,false⟩)], live := [true] }
    cells := [(0,[10,20,30])]
    spans := [(4,base,size,w)] }
example : ¬ Agree [] (loanWorld 0 2 true) (loanWorld 1 2 true) := by simp [Agree,loanWorld]
example : ¬ Agree [] (loanWorld 0 2 true) (loanWorld 0 1 true) := by simp [Agree,loanWorld]
example : ¬ Agree [] (loanWorld 0 2 true) (loanWorld 0 2 false) := by simp [Agree,loanWorld]
example : (ThorHeap.view 4 (loanWorld 1 2 false)).1 =
    .ok ⟨⟨0,false⟩,1,2,false⟩ := by rfl
example : Sim (Agree []) (ThorHeap.window false 4 5 0 1) (ThorHeap.window true 4 5 0 1) :=
  ThorHeap.window_sim _ _ _ _ _
def privateOperand (a : Inputs) : Inputs :=
  { a with integer := fun n => ThorSemantics.bind (assign 7 .integer (.num 9)) (fun _ => a.integer n) }
example (s : Source) (t : Target) (ok : accepts s t)
    (a : Inputs) (h : Operands [] a a) :
    Sim (Agree []) (source a s) (target (privateOperand a) t) := by
  apply validated_sim _ s t ok
  refine ⟨?_,h.2⟩
  intro n
  have hh := sim_bind (private_temp [] 7 (.num 9) (by simp)) (fun _ => h.1 n)
  exact hh
-- The target can keep a private scalar inside the body, including if a
-- continue reaches the post expression or a cleanup exits abruptly.
example (fuel : Nat) (a b : Inputs) (h : Operands [] a b)
    (g : Action Bool) (hg : Sim (Agree []) g g)
    (k : Result → Cmd) (hk : ∀ r, Sim (Agree []) (k r) (k r))
    (post : Cmd) (hp : Sim (Agree []) post post) :
    Sim (Agree [])
      (loop 5 g (ThorSemantics.bind (source a (.element false 0 1)) k) post fuel)
      (loop 5 g (ThorSemantics.bind (target b (.subscript false 0 1)) k) post fuel) :=
  sim_loop hg (sim_bind (validated_sim h _ _ (by decide +kernel)) hk) hp _ _
-- A second evaluation can change the observable trace even for equal results.
example : ¬ Sim (Agree []) (mark 1) (seq (mark 1) (mark 1)) := by
  intro h
  have bad := (h {} {} (by simp [Agree])).2.1
  simp [mark,seq,ThorSemantics.bind] at bad
'''
        with verify.kernel((*verify.MODELS, 'ThorAccounting', 'ThorCore', 'ThorProgram', 'ThorHeap')) as (lean, path):
            path.write_text('import ThorHeap\n' + script, encoding='utf-8')
            lean(str(path))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_replay_and_corrupt_normal_forms(self):
        pairs = []
        for program in (EFFECTS, NESTED, MATRIX, SNAPSHOT):
            pairs.extend(self.unit(program).read())
        for form in ('interval', 'constant', 'selection', 'element', 'fixed', 'slice'):
            self.assertTrue(any(p.source.startswith('.' + form + ' ') for p in pairs))
        # A second line of defence if the structural reader ever admits a
        # malformed pairing. Exercise the actual Lean decision procedure.
        wrong = [
            ('.constant false false 1 0 1', '.literal false 1 0 1 .ge .le'),
            ('.interval true false 1 2 3', '.saved false 1 2 3 .gt .le'),
            ('.interval true false 1 2 3', '.saved true 1 2 3 .ge .le'),
            ('.interval true false 1 2 3', '.saved false 1 3 2 .ge .le'),
            ('.interval true false 1 2 3', '.saved false 1 2 2 .ge .le'),
            ('.element false 1 2', '.subscript true 1 2'),
            ('.element true 1 2', '.subscript true 3 2'),
            ('.fixed false 1 3 (-1)', '.direct false 1 3 1'),
            ('.slice 1 none (some 2)', '.section 1 (some 2) none'),
            ('.slice 1 (some 2) (some 3)', '.section 1 (some 2) (some 2)'),
        ]
        before = '.selection 1 [(.lt,2,3),(.ge,4,5)] 6'
        for dispatch in (
            '1 [(.ge,4,5),(.lt,2,3)] 6',
            '1 [(.le,2,3),(.ge,4,5)] 6',
            '1 [(.lt,2,3),(.ge,4,5)] 0',
            '1 [(.lt,2,3)] 6',
            '1 [(.lt,2,5),(.ge,4,3)] 6',
            '2 [(.lt,2,3),(.ge,4,5)] 6',
        ):
            wrong.append((before, '.dispatch ' + dispatch))
        checks = '\n'.join(
            f'example : accepts ({s}) ({t}) = false := by decide +kernel' for s, t in wrong
        )
        with verify.kernel(verify.MODELS) as (lean, script):
            script.write_text(verify.replay_script(pairs) + checks + '\n', encoding='utf-8')
            lean(str(script))
            interval = next(p for p in pairs if p.rule == 'expr-interval')
            bad = replace(interval, source=wrong[0][0], target=wrong[0][1])
            script.write_text(verify.replay_script([bad]), encoding='utf-8')
            with self.assertRaisesRegex(RuntimeError, 'decide'):
                lean(str(script))

    def test_mutated_actual_odin(self):
        # Reproduce the double underscore that can occur in a temporary path.
        self.source = self.source.with_name('name__with__underscores.thor')
        unit = self.unit(EFFECTS)
        original = unit.read()
        private = PREFIX.search(unit.odin)[0]
        code = unit.odin

        # Expand shorthand in our mutation templates only. The actual
        # source locations and collection names must survive unchanged.
        def expand(template):
            return re.sub(r'__(?!thor_runtime:)', private, template)

        def swap(pattern, text):
            a, b = re.search(pattern, text).groups()
            return text.replace(a + b, b + a, 1)

        # Private names can be consistently renamed without changing the program.
        renamed = re.sub(expand(r'__owned_value_(\d+)'), expand(r'__owned_value_900\1'), code)
        self.assertNotEqual(code, renamed)
        other = replace(unit, odin=renamed + '\n// harmless trailing comment\n').read()
        self.assertEqual(original, other)

        changes = [
            ('constant relation', '(3) < (4)', '(3) <= (4)'),
            ('lower', ') >= (__owned_value_', ') > (__owned_value_'),
            ('upper', ') <= (__owned_value_', ') < (__owned_value_'),
            ('negation', ':= !((', ':= (('),
            ('repeat evaluation', ' = mark(3,2)', ' = mark(2,1)'),
            ('drop operand', ' = mark(1,0)', ' = 0'),
            ('hoist', 'if flag &&', '_ = mark(1,0)\n    if flag &&'),
            ('guard', 'if flag &&', 'if flag ||'),
            ('witness', 'true ? (mark(1,0))', 'true ? (mark(3,2))'),
            ('private binding', 'return __owned_range_result_', 'return __owned_range_result_21'),
            ('copy array', 'base := &((__capture_', 'base := ((__capture_'),
            (
                're-evaluate view',
                'base := buffer((__capture_0^))',
                'base := buffer(buffer((__capture_0^)))',
            ),
            ('capture', '(&(a), &(i),', '(&(i), &(a),'),
            ('mode', '(&(a), &(i),', '(a, &(i),'),
            ('source location', ',"choose"}', ',"main"}'),
            ('length', 'normalize(len(', 'normalize(cap('),
            ('bounds', 'checked=true', 'checked=false'),
            ('unit stride', '(a)[3]', '(a)[2]'),
            ('pointer result', 'return &(__access_', 'return (__access_'),
            ('omitted low', ')[:__sequence.', ')[1:__sequence.'),
            ('endpoint alias', '_bound_1,{', '_bound_0,{'),
            ('selector', ':= mark(1,i)', ':= mark(1,0)'),
            ('dead validation', 'if false {switch', 'if true {switch'),
            ('switch predicate', ') < (mark(2,-3))', ') <= (mark(2,-3))'),
            ('fallback', 'return 22', 'return 23'),
            ('switch arm', 'return 99', 'return mark(8,99)'),
            ('arm capture', 'mark(6,(__capture_1))', 'mark(6,(__capture_0))'),
            ('cleanup', 'defer _ = mark', '_ = mark'),
            ('early return', 'return mark(3,0)', 'return\nmark(3,0)'),
            ('import', '"__thor_runtime:sequence"', '"other:sequence"'),
            ('additional operation', 'trace = 0', 'trace = 0; trace += 1'),
        ]
        mutations = [(label, code.replace(expand(old), expand(new), 1)) for label, old, new in changes]
        mutations.append(('interval order', swap(r'(.* = mark\(1,0\)\n)(.* = mark\(2,1\)\n)', code)))
        mutations.append(('endpoint order', swap(r'(.* := mark\(2,-3\)\n)(.* := mark\(3,-1\)\n)', code)))
        helper = re.search(expand(r'__access_\d+_\d+ :: proc [^\n]+\n.*?\n}\n'), code, re.S)[0]
        missing = code.replace(helper, '', 1)
        mutations.extend(
            [
                ('missing', missing),
                ('duplicate', code.replace(helper, helper * 2, 1)),
                ('wrong scope', missing.replace('main :: proc() {', 'main :: proc() {\n' + helper)),
                (
                    'extra helper',
                    code.replace(helper, helper.replace(expand('__access_'), expand('__access_9')) + helper),
                ),
            ]
        )
        for label, changed in mutations:
            with self.subTest(label=label):
                self.assertNotEqual(code, changed)
                with self.assertRaises(Mismatch):
                    replace(unit, odin=changed).read()

    def test_unsupported_never_counts_as_a_proof(self):
        for body in (
            '_ = 42',
            'x := 1.5; _ = x in 1.0..=2.0',
            'a := [2]f64{1,2}; s := a[:]; _ = s[-1]',
            'i := 1; _ = i in 0..<2; f := 0.5; _ = f in 0.0..<1.0',
        ):
            with self.subTest(body=body):
                unit = self.unit('package main\nmain :: proc(){ ' + body + ' }\n')
                with self.assertRaises(Outside):
                    unit.read()
        with self.assertRaises(Outside):
            verify.replay([])
        unit = self.unit(NESTED)
        with self.assertRaises(Outside):
            replace(unit, packet={'sources': unit.packet['sources'] * 2}).read()
        with self.assertRaisesRegex(Outside, 'file node'):
            replace(unit, raw=unit.raw + '\n').read()
        with self.assertRaisesRegex(Outside, 'comparison operator'):
            replace(unit, raw=unit.raw.replace('case < 0', 'case > 0')).read()
        pairs = unit.read()
        with self.assertRaises(Outside):
            replace(pairs[0], target='0)\n#eval true').theorem()

    def test_command_non_success_states(self):
        unit = self.unit(EFFECTS)
        candidate = self.root / 'changed.odin'
        candidate.write_text(unit.odin.replace('checked=true', 'checked=false', 1), encoding='utf-8')
        cmd = [
            sys.executable,
            str(base.ROOT / 'tools/verify_translation.py'),
            '--compiler',
            str(base.RUST.resolve()),
            '--json',
            str(self.source),
            '--odin',
            str(candidate),
        ]
        for raw, code, status in (
            (EFFECTS, 1, 'mismatch'),
            ('package main\nmain :: proc() { _ = 1 }\n', 2, 'unsupported'),
            ('package main\nmain :: proc( {\n', 3, 'error'),
        ):
            with self.subTest(status=status):
                self.source.write_bytes(raw.encode())
                result = subprocess.run(cmd, capture_output=True, text=True, cwd=self.root, timeout=90)
                self.assertEqual(result.returncode, code, result.stderr + result.stdout)
                report = json.loads(result.stdout)
                self.assertEqual(report['status'], status)
                self.assertNotIn('sites', report)
                self.assertTrue(report['detail'])

    def test_nested_witness_mutations(self):
        unit = self.unit(NESTED)
        unit.read()
        for label, pattern, replacement in (
            ('type helper', r'_query\(', '('),
            ('witness branch', r'false \?', 'true ?'),
            ('fallback position', r'type_proc_return_type\((.+?),0\)', r'type_proc_return_type(\1,1)'),
            ('constant arm', r'return -1', 'return 1'),
            ('ordinary name', r'\bclassify\(i\)', 'f(i)'),
        ):
            with self.subTest(label=label):
                mutated, count = re.subn(pattern, replacement, unit.odin, count=1)
                self.assertEqual(count, 1)
                with self.assertRaises(Mismatch):
                    replace(unit, odin=mutated).read()

    def test_type_correct_wrong_translations(self):
        # The corrupted program is still well typed. All its accesses remain
        # within bounds. Demonstrate a wrong observable result for each rule.
        unit = self.unit(EFFECTS)
        unit.read()
        changed = unit.odin
        for old, new in [
            (' = mark(3,2)', ' = mark(2,1)'),
            ('(a)[3]', '(a)[2]'),
            ('_bound_1 := mark(3,-1)', '_bound_1 := mark(3,-2)'),
            (') >= (mark(3,-2))', ') > (mark(3,-2))'),
        ]:
            self.assertEqual(unit.odin.count(old), 1)
            individual = replace(unit, odin=unit.odin.replace(old, new))
            with self.subTest(change=new), self.assertRaises(Mismatch):
                individual.read()
            changed = changed.replace(old, new)

        candidate = self.root / 'fixture.odin'
        output = self.root / ('fixture.exe' if os.name == 'nt' else 'fixture')
        expected = (
            EXPECTED.replace('1234\n', '1224\n')
            .replace('1 55 55', '1 55 33')
            .replace('[22, 33]', '[22]')
            .replace('123 99 true', '1234 22 true')
        )
        for code, observations in [(unit.odin, EXPECTED), (changed, expected)]:
            candidate.write_bytes(code.encode())
            cmd = [
                os.environ.get('THOR_ODIN', 'odin'),
                'run',
                str(candidate),
                '-file',
                '-collection:__thor_runtime=' + str(base.ROOT / 'runtime'),
                '-out:' + str(output),
            ]
            result = subprocess.run(cmd, cwd=self.root, text=True, capture_output=True, timeout=90)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), observations)
