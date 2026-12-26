"""Language obligations, executable reference semantics and native comparisons."""
import copy
import itertools
import shutil
import unittest

from tests import test_rust_compiler as base
from tools import check_semantics as spec
from tools import check_vet_proof as audit
from tools import check_vet_source as proof


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = spec.read()
        cls.tests = spec.native_tests()
        cls.tour = (spec.ROOT/'README.md').read_text(encoding='utf-8')

    def test_catalog(self):
        spec.check(self.rules, self.tests, self.tour)
        text = spec.DOC.read_text(encoding='utf-8')
        generated = spec.render(self.rules, text)
        self.assertEqual(generated, text)
        with self.assertRaisesRegex(ValueError, 'marker'):
            spec.render(self.rules, text + spec.MARKER)
        with self.assertRaisesRegex(ValueError, 'duplicate JSON'):
            spec.unique([('id', 1), ('id', 2)])

    def test_fail_on_drift(self):
        with self.assertRaisesRegex(ValueError, 'coverage mismatch'):
            spec.check(self.rules, self.tests, self.tour.replace(
                '## Thor extensions\n', '## Thor extensions\n- [New](#new-rule)\n'))
        with self.assertRaisesRegex(ValueError, 'missing ownership'):
            spec.check(self.rules, self.tests, self.tour.replace(
                '#### Clause reference\n', '#### Clause reference\n| `.new(x)` |\n'))
        for key, message in [('eval-choice', 'missing core'), ('contract-write', 'missing ownership')]:
            with self.assertRaisesRegex(ValueError, message):
                spec.check([r for r in self.rules if r['id'] != key], self.tests, self.tour)
        with self.assertRaisesRegex(ValueError, 'repeated ID'):
            spec.check(self.rules*2, self.tests, self.tour)
        with self.assertRaisesRegex(ValueError, 'unknown native'):
            spec.check(self.rules, self.tests - set(self.rules[0]['tests']), self.tour)

    def test_rejection_is_required(self):
        for value in (None, '', '   ', self.rules[0]['rule']):
            rules = copy.deepcopy(self.rules)
            rules[0]['reject'] = value
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, 'rejection condition'):
                spec.check(rules, self.tests, self.tour)

    def test_finite_check_needs_exact_evidence(self):
        for change in ({'domain': ''}, {'tests': []}, {'tests': ['unrelated']}):
            rules = copy.deepcopy(self.rules)
            finite = next(r['bounded'] for r in rules if 'bounded' in r)
            finite.update(change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, 'finite check'):
                spec.check(rules, self.tests, self.tour)

    def test_unsubstantiated_replay(self):
        for change in ({'scope': ''}, {'claims': []}, {'claims': ['bad()']},
                       {'validation': {'mode': 'odin', 'test': 'elsewhere'}},
                       {'validation': {'mode': 'verified', 'test': 'elsewhere'}}):
            rules = copy.deepcopy(self.rules)
            evidence = next(e for r in rules for e in r.get('lean', []) if 'validation' in e)
            evidence.update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                spec.check(rules, self.tests, self.tour)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_model_and_theorem_are_distinct(self):
        models = ('ThorLower',)
        with proof.kernel(models) as (lean, script):
            for symbol, name, message in [
                    ('ThorLower.absent', 'ThorLower.preserves', 'missing model declaration'),
                    ('ThorLower.spec', 'ThorLower.absent', 'missing theorem'),
                    ('ThorLower.preserves', 'ThorLower.preserves', 'missing model declaration'),
                    ('ThorLower.spec', 'ThorLower.spec', 'missing theorem')]:
                script.write_text(audit.audit_script(models, [name], [symbol]), encoding='utf-8')
                with self.subTest(name=name, symbol=symbol), self.assertRaisesRegex(RuntimeError, message):
                    lean(str(script))


class Execution(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def compare(self, source, lines):
        self.source.write_text(source, encoding='utf-8')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines(), lines)

    def test_slice_snapshot(self):
        self.compare('''package main
import "core:fmt"
shrink :: proc(s: ^[]int) -> int { s^ = s^[:2]; return -1 }
main :: proc() {
    a := [3]int{11,22,33}
    s := a[:]
    x := s[shrink(&s)]
    fmt.println(x, len(s))
    s = a[:]
    t := s[shrink(&s):]
    fmt.println(t, len(s))
    s = a[:]
    s[shrink(&s)] = 44
    fmt.println(a, len(s))
}
''', ['33 2', '[33] 2', '[11, 22, 44] 2'])

    def test_native_and_promoted_delivery(self):
        self.compare('''package main
import "core:fmt"
plain :: fn(n: int) -> (v: int) { v = n; defer v += 10; return }
owned :: fn(n: int) -> (v: int, xs: []int) {
    v = n
    xs = make([]int, 2)
    defer v += 10
    return
}
tag :: fn(n: int) -> int {
    v, ys := owned(n)
    defer delete(ys)
    return v
}
main :: proc() {
    a, xs := owned(1)
    defer delete(xs)
    b := #run tag(1)
    fmt.println(plain(1), #run plain(1), a, b, len(xs))
}
''', ['1 1 11 11 2'])

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_control_and_storage(self):
        # The native procedure and the model share only the event numbers.
        # Keep expected traces independent so two matching mistakes still fail.
        cases = [
            ([1, 2, 4, 5, 6, 8, 9], 1),  # normal body
            ([1, 2, 5, 6, 8, 9], 1),     # continue runs post
            ([1, 2, 5, 8, 9], 1),        # break skips post
            ([1, 2, 5, 9], 0),           # snapshot survives cleanup
        ]
        self.compare('''package main
import "core:fmt"
mark :: proc(n: int) { fmt.print(n, ",", sep="") }
advance :: proc() -> int { mark(6); return 1 }
work :: proc(path: int) -> (result: int) {
    result = 0
    defer result += 10
    defer mark(9)
    mark(1)
    for i := 0; i < 1; i += advance() {
        mark(2)
        defer mark(5)
        if path == 1 { continue }
        if path == 2 { break }
        if path == 3 { return }
        mark(4)
    }
    mark(8)
    result = 1
    return
}
main :: proc() {
    for path in 0..<4 {
        n := work(path)
        fmt.printfln("|%d", n)
    }
}
''', [''.join(f'{i},' for i in trace)+f'|{n}' for trace, n in cases])
        declarations = [CONTROL]
        for path, (trace, result) in enumerate(cases):
            declarations.append(f'example : observed {path} = ({trace}, {result}) := by decide +kernel')
        with proof.kernel(MODELS) as (lean, script):
            script.write_text('\n'.join(declarations)+'\n', encoding='utf-8')
            lean(str(script))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_request_table(self):
        # Exhaustive over the selector's inputs. Eligibility itself is supplied.
        declarations = ['import ThorSemantics', 'open ThorSemantics']
        for mode, demand in itertools.product(('required', 'normal', 'aggressive', 'override'),
                                               ('optional', 'constant', 'explicitRun')):
            for fn, valid, barrier, debug in itertools.product((False, True), repeat=4):
                fallback = 'runtime' if demand == 'optional' else 'reject'
                if not valid or (barrier and mode != 'override'):
                    phase = fallback
                elif demand == 'explicitRun' or mode in ('aggressive', 'override'):
                    phase = 'execute'
                elif not fn:
                    phase = fallback
                elif demand == 'constant' or (mode == 'normal' and not debug):
                    phase = 'execute'
                else:
                    phase = fallback
                flags = ','.join(str(b).lower() for b in (fn, valid, barrier, debug))
                request = f'⟨.{mode},.{demand},{flags}⟩'
                declarations.append(f'example : selectPhase {request} = .{phase} := by rfl')
        with proof.kernel(MODELS) as (lean, script):
            script.write_text('\n'.join(declarations)+'\n', encoding='utf-8')
            lean(str(script))


MODELS = ('VetAccess', 'VetSource', 'VetOwnership', 'VetGenerations', 'ThorLower', 'ThorSemantics')
CONTROL = '''import ThorSemantics
open ThorSemantics

def inc : Cmd := ThorSemantics.bind (load 1 .integer) fun v =>
  match v with
  | .num n => assign 1 .integer (.num (n+10))
  | _ => stop .rejected

def delivered (mode : Delivery) := deliver mode 1 .integer
  (seq (assign 1 .integer (.num 1)) (scope (returnSlot mode 1 .integer) inc)) {}
example : (delivered .native).1 = .ok (.num 1) := by rfl
example : (delivered .promoted).1 = .ok (.num 11) := by rfl

def body (path : Nat) : Cmd :=
  scope (seq (mark 2) (match path with
    | 1 => stop (.cont 7)
    | 2 => stop (.brk 7)
    | 3 => returnSlot .native 1 .integer
    | _ => mark 4)) (mark 5)

def trial (path : Nat) : Cmd :=
  let g : Action Bool := fun s => (.ok (s.trace.length < 2),s)
  let iter := loop 7 g (body path) (mark 6) 2
  let finish := seq (mark 8) (seq (assign 1 .integer (.num 1)) (returnSlot .native 1 .integer))
  let run := seq (mark 1) (seq iter finish)
  seq (assign 1 .integer (.num 0)) (scope (scope run (mark 9)) inc)

def observed (path : Nat) : List Nat × Int :=
  match deliver .native 1 .integer (trial path) {} with
  | (.ok (.num result),s) => (s.trace,result)
  | _ => ([], -1)

example : (loop 7 (done true) (mark 1) (mark 2) 3 {}).1 = .error .limit := by rfl
example : (loop 7 (done true) (stop (.cont 1)) (mark 2) 3 {}).1 = .error (.cont 1) := by rfl
example : (loop 7 (done true) (stop (.brk 1)) (mark 2) 3 {}).1 = .error (.brk 1) := by rfl
example : scope (stop .trap) (mark 8) {} = (.error .trap,{}) := by rfl
example : scope (stop (.returned [])) (stop .trap) {} = (.error .trap,{}) := by rfl
example : (seq (assign 1 .boolean (.num 0)) (mark 1)) {} = (.error .rejected,{}) := by rfl

def initial := (allocate 1 [11,22,33] {}).2
def view : View := ⟨⟨0,true⟩,0,3,true⟩
def update : Action Int := ThorSemantics.bind (writeAt view (-1) 44) fun _ => done (-1)
def reclaim : Action Int := ThorSemantics.bind (release 1) fun _ => done (-1)
example : (index (capture 1 true) update initial).1 = .ok 44 := by rfl
example : (index (capture 1 true) reclaim initial).1 = .error .invalid := by rfl
example : (readAt view (-3) initial).1 = .ok 11 := by rfl
example : (readAt view (-4) initial).1 = .error .trap := by rfl
example : (readAt view 3 initial).1 = .error .trap := by rfl
example : (readAt {view with size := 0} (-1) initial).1 = .error .trap := by rfl
example : (writeAt {view with writable := false} 1 7 initial).1 = .error .rejected := by rfl
example : (project view (-1) 1 initial).1 = .error .trap := by rfl
example : (project view 0 3 initial).1 = .ok {view with header := ⟨0,false⟩} := by rfl
example : (seq (borrow 1 2) (release 2) initial).1 = .error .invalid := by rfl
example : (seq (release 1) (release 1) initial).1 = .error .invalid := by rfl
example : (readAt view 0 (transfer 1 2 initial).2).1 = .error .invalid := by rfl
example : (readAt view 0 (seq (release 1) (allocate 1 [0]) initial).2).1 = .error .invalid := by rfl
'''
