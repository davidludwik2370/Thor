"""Check actual emission, kernel consequences and native observations independently."""
import itertools
import json
import re
import unittest

from tests import test_rust_compiler as base
from tests.test_translation_input import COMPUTED, DIRECT, REBIND
from tests import test_translation_input as input_tests, test_translation_package as package_tests
from tools import translation_input as reader, verify_translation as driver
from tools.translation_sites import Mismatch, Outside


def routine(body, padding=0):
    return ('package main\npick :: proc(i:int)->int {return i}\n'
            'work :: proc(xs: []int,i,j:int)->int { ' + ' '*padding + body + ' }\nmain :: proc() {}\n')


# Slot 0 starts one cell into root 0. Slot 1 denotes another backing
# allocation. No effects of an explicit call are supplied by this test.
OBSERVE = """
open ThorEvaluation ThorSemantics
def entry (i : Int) : World := {
  vars := [(2,.num i)]
  heap := {slots := [(0,⟨0,false⟩),(1,⟨1,true⟩)], live := [true,true]}
  spans := [(0,1,2,true)]
  cells := [(0,[3,4,5]),(1,[8,9])]
}
def applyAt (run : Machine) (m : Bounds) (i : Int) (depth : Nat) :=
  let ps := (derive false src).getD []
  let u := single (operations ps)
  bodyOf run m [u] depth u (word "apply") (entry i)
def answer (r : Except Stop Unit × World) (n : Int) (xs : List Int) :=
  match r with
  | (.error (.returned [.num value]),s) =>
    value == n && s.cells.lookup 0 == some xs && s.cells.lookup 1 == some [8,9] &&
    s.trace == [6] ++ word "rebind" && (s.heap.get 3).any (fun (h : VetGenerations.Header) => h.root == 1) &&
    decide (s.vars.lookup 4 = some (Scalar.num n))
  | _ => false
def stopped (r : Except Stop Unit × World) (e : Stop) (trace : Bytes) :=
  match r with
  | (.error why,t) => decide (why = e) && t.cells == (entry 0).cells && t.trace == trace
  | _ => false
#guard answer (applyAt instruction .checked (-1) 1) 9 [3,4,0]
#guard answer (applyAt statement .unchecked (-2) 1) 8 [3,0,5]
#guard stopped (applyAt instruction .checked 2 1) .trap []
#guard stopped (applyAt instruction .unchecked (-3) 1) .invalid []
#guard stopped (applyAt instruction .checked 0 0) .limit ([6] ++ word "rebind")
"""


class Evaluation(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    emit = input_tests.Operands.emit
    dependency = package_tests.Packages.dependency

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)
        cm = driver.kernel(reader.EVALUATION_MODELS)
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def replay(self, source, target):
        return reader.replay(source.encode(), target.encode(), self.source, *self.engine, evaluation=True)

    def reduce(self, source, target, goals):
        lean, script = self.engine
        definitions = reader.definitions(source.encode(), target.encode(), self.source)
        script.write_text('import ThorEvaluation\n' + definitions + goals)
        lean(str(script))

    def reject(self, source, target, *changes):
        for old, new in changes:
            altered = target.replace(old, new, 1)
            with self.subTest(old=old, new=new):
                self.assertNotEqual(altered, target)
                with self.assertRaises(Mismatch):
                    self.replay(source, altered)

    def test_nested_captures(self):
        src = routine('s := xs; x :> i; return pick(s[pick(s[-x])])')
        dst = self.emit(src)
        result = self.replay(src, dst)
        self.assertEqual(result['theorem'], 'ThorExprReplay.checked')
        pre = re.search(r'__thor_[a-f0-9]{12}_', dst).group()
        self.reject(src, dst, ('&(s), &(x)', '&(x), &(s)'),
                    ('&(x)', 'x'), ('capture_1^', 'capture_0^'),
                    ('pick(__thor_', '-pick(__thor_'),
                    ('-(__thor_', '(__thor_'), ('checked=true', 'checked=false'),
                    ('"work"', '"pick"'), ('_base :=', '_other :='),
                    (f'{pre}capture_0, {pre}capture_1', f'&({pre}capture_0^), {pre}capture_1'))
        # A consistent rename is still a different artifact from this path.
        changed = dst.replace(pre, '__thor_' + ('0' if pre[7] != '0' else '1') + pre[8:])
        with self.assertRaises(Mismatch):
            self.replay(src, changed)
        with self.assertRaises(Mismatch):
            self.replay(src, dst + ' // extra bytes\n')

    def test_nested_destinations(self):
        src = routine('xs[xs[i]], xs[j] = xs[pick(j)], xs[xs[i]]; return xs[i]')
        dst = self.emit(src)
        result = self.replay(src, dst)
        self.assertEqual(result['production'], 'expressions')
        self.reject(src, dst, ('_1_end}', '_0_end}'), ('return &(', 'return ('),
                    ('))))^,', ')))),'),
                    ('(xs, i, ^type_of', '(xs, j, ^type_of'),
                    ('(xs, j, type_of', '(xs, i, type_of'))
        with self.assertRaises(Mismatch):
            self.replay(src.replace('xs[xs[i]]', 'xs[xs[j]]', 1), dst)

    def test_capture_scope_and_guard(self):
        src = routine('x := i; { x := j; xs[x] = xs[xs[x]] }; '
                      'if xs[x] == 0 || xs[xs[j]] == 1 { return -pick(xs[x]) }; return x')
        dst = self.emit(src)
        result = self.replay(src, dst)
        self.assertEqual(result['theorem'], 'ThorExprReplay.checked')
        self.reject(src, dst, ('x := j', 'x := i'), (' || ', ' && '), ('-pick(', 'pick('),
                    ('&(x)', '&(j)'), ('x := j', 'y := j'))
        for wrong in ('z := j; xs[z] = xs[xs[unknown]]', 'x := j; x := 0',
                      'x := xs; xs[x] = xs[xs[x]]'):
            with self.subTest(wrong=wrong), self.assertRaises(Outside):
                self.replay(src.replace('x := j; xs[x] = xs[xs[x]]', wrong), dst)

    def test_nested_rebinding(self):
        src = '''package main
swap :: proc(a: ^[]int, b: []int) -> int { a^ = b; return 0 }
work :: proc(xs, ys: []int) -> int { t := xs; return t[swap(&t, ys)] }
main :: proc() {}
'''
        dst = self.emit(src)
        result = self.replay(src, dst)
        self.assertEqual(result['production'], 'expressions')
        self.reject(src, dst, ('swap(&(', 'swap(('), ('(t), ys,', '(t), xs,'),
                    ('_base := (', '_base := &('), ('t := xs', 't := ys'))
        # Check the semantic observation in both engines. The original
        # header selects root 0 even after the local header is replaced.
        lean, script = self.engine
        script.write_text('import ThorExprReplay\n' + reader.definitions(src.encode(), dst.encode(), self.source) + '''
open ThorSemantics ThorEvaluation
def initial : World := {
  heap := {slots := [(0,⟨0,false⟩),(1,⟨1,false⟩)],live := [true,true]}
  spans := [(0,0,2,true),(1,0,2,true)]
  cells := [(0,[7,8]),(1,[9,10])]}
def result (engine : Machine) (depth : Nat) : Bool :=
  let u := single (operations ((derive false src).getD []))
  match bodyOf engine .checked [u] depth u (word "work") initial with
  | (.error (.returned [.num 7]),s) => s.trace == [4] ++ word "swap"
  | _ => false
example : result statement 1 = true := by decide +kernel
example : result ThorExprComposition.engine 1 = true := by decide +kernel
example : result ThorExprComposition.engine 0 = false := by decide +kernel
''')
        lean(str(script))


    def test_placement(self):
        # The old generator would accept moving this helper out of the
        # return block into the procedure. The use has the same spelling.
        src = routine('if i == 0 { return xs[j] }; return 0')
        dst = self.emit(src)
        result = self.replay(src, dst)
        self.assertEqual(result['production'], 'expressions')
        a = dst.index('\n__thor_')
        b = dst.index('\n}\n', a) + 3
        insertion = dst.index('{', dst.index('work ::')) + 1
        misplaced = dst[:insertion] + dst[a:b] + dst[insertion:a] + dst[b:]
        self.assertNotEqual(dst, misplaced)
        with self.assertRaises(Mismatch):
            self.replay(src, misplaced)

    def test_structured_frames(self):
        lean, script = self.engine
        reader.expressions(lean, script)
        lean('-o', str(script.parent / 'ThorExprTree.olean'), 'proofs/ThorExprTree.lean')
        script.write_text('''import ThorExprTree
open ThorTree ThorExprTree ThorInput
def t : Tree :=
  .attempt [true, false] 0 (.propagate [22,5] (some 17))
    (.cond (.leaf (.localRef 5)) (.leaf (.subscript 9 (.localRef 5))) .trap)
    (.pair (.leaf (.localRef 9)) (.leaf (.replace [102] 3 9)))
example : ThorExprNative.slots (support t) = [5,9,22,17,3] := by decide +kernel
example : liftBody 1000 t = t := restored _ _
example : (ThorExprNative.native [(7,42),(1,0),(7,99),(0,8)]) = [(7,42),(1,0),(0,8)] :=
  by decide +kernel
example : applyEdits [1,2,3,4] 0 [⟨1,3,[0]⟩,⟨2,4,[10]⟩] = none := by decide +kernel
example : applyEdits [1,2,3,4] 0 [⟨1,1,[0]⟩,⟨1,3,[10]⟩] = some [1,0,10,4] := by decide +kernel
example : ∀ c dst, stores c dst t = assignSource c dst t := fun c dst => ThorExprTree.assignment c dst t
''')
        lean(str(script))


    def test_header(self):
        target = self.emit(REBIND)
        r = self.replay(REBIND, target)
        self.assertEqual(r['theorem'], 'ThorEvaluation.generated')
        self.reduce(REBIND, target, OBSERVE)
        self.reject(REBIND, target, ('&(s)', '&(b)'), ('rebind(&s,b)', 'rebind(&s,values)'),
                    ('^, other =', '^, i ='), ('_capture_0^)', '_capture_1)'),
                    ('checked=true', 'checked=false'), ('return &(', 'return ('))

    def test_late_address_and_extra_write(self):
        # These agree on some inputs, including equal buffers filled with
        # zeros. Neither the selected place nor the event sequence agrees.
        dst = self.emit(REBIND)
        altered, count = re.subn(
            r'    (\(__thor_\w+_address_.*?\)\^), other = (rebind\(&s,b\)), (.*)',
            r'    v := \2; \1, other = v, \3', dst)
        self.assertEqual(count, 1)
        self.reduce(REBIND, altered, """
example : (derive false src).isSome = true := by decide +kernel
example : accepts src dst = false := by decide +kernel
example : generated src dst filePath salt = false := by decide +kernel
""")
        src = routine('if i == j { return 0 }; xs[0] = 1; return i')
        dst = self.emit(src)
        altered = dst.replace('return 0', 'return 0; xs[0] = 1')
        self.assertNotEqual(altered, dst)
        self.reduce(src, altered, """
example : (derive false src).isSome = true := by decide +kernel
example : accepts src dst = false := by decide +kernel
example : generated src dst filePath salt = false := by decide +kernel
""")

    def test_identity_call(self):
        target = self.emit(COMPUTED)
        r = self.replay(COMPUTED, target)
        self.assertEqual(r['theorem'], 'ThorEvaluation.generated')
        duplicated = re.sub(r'pick\((\(\w+\))\)', r'pick(pick(\1))', target, count=1)
        self.assertNotEqual(duplicated, target)
        self.reduce(COMPUTED, duplicated, """
example : (derive false src).isSome = true := by decide +kernel
example : accepts src dst = false := by decide +kernel
example : generated src dst filePath salt = false := by decide +kernel
""")

    def test_direct_and_overlap(self):
        for source in [DIRECT, routine('xs[0], xs[0] = pick(i), pick(j); return xs[0]'),
                       routine('a := xs[1:3]; b := a[:]; b[0], xs[1] = i, j; return a[0]')]:
            with self.subTest(source=source):
                target = self.emit(source)
                self.replay(source, target)
        self.reject(source, target, ('b[0], xs[1]', 'xs[1], b[0]'),
                    ('[1:3]', '[0:3]'), ('i, j;', 'j, i;'))

    def test_short_circuit(self):
        source = routine('if i == 0 || pick(j) == 5 && pick(i) == 2 { return 9 }; return 4')
        target = self.emit(source)
        r = self.replay(source, target)
        self.assertEqual(r['theorem'], 'ThorEvaluation.generated')
        self.reject(source, target, ('||','&&'), ('&&','||'), ('pick(j)','pick(pick(j))'),
                    ('return 9','return 9; xs[0] = 8'), ('return 4','return 9'))
        self.reduce(source, target, """
open ThorEvaluation ThorSemantics
def probeWork (i j : Int) (n : Int) (count : Nat) :=
  let mod := single (operations ((derive false src).getD []))
  let s : World := {vars := [(1,.num i),(2,.num j)]}
  match bodyOf instruction .checked [mod] 1 mod (word "work") s with
  | (.error (.returned [.num value]),u) =>
    value == n && u.trace == (List.replicate count ([4] ++ word "pick")).flatten
  | _ => false
#guard probeWork 0 1 9 0
#guard probeWork 1 1 4 1
#guard probeWork 2 5 9 2
#guard probeWork 3 5 4 2
""")

    def test_sections(self):
        for bound in ('-2:', ':j', 'i:-1', 'i:i', 'pick(i):j', 'pick(i):pick(i)'):
            source = routine(f'y := xs[{bound}]; return y[-1]')
            with self.subTest(bound=bound):
                target = self.emit(source)
                r = self.replay(source, target)
                self.assertEqual(r['theorem'], 'ThorEvaluation.generated')
        self.reject(source, target, ('_bound_1 := pick((', '_bound_1 := (('),
                    ('_bound_0 := pick((', '_bound_0 := (('),
                    ('[:0]', '[:1]'), ('checked=true', 'checked=false'),
                    ('_default_value((', '_other(('))

    def test_order_of_definitions(self):
        # The emitter sorts definitions by bytes, replacements by source position.
        for pad in (0, 40):
            source = 'package main\nwork :: proc(xs: []int,i,j:int)->int { ' + ' '*pad + (
                'if xs[i] == 1 || xs[j] == 2 { return i }; return j }\nmain :: proc(){}\n')
            target = self.emit(source)
            offsets = re.findall(r'access_(\d+)_\d+ ::', target)
            self.assertEqual(len(offsets), 2)
            self.assertEqual(offsets, sorted(offsets))
            self.assertEqual(int(offsets[0]) < int(offsets[1]), pad == 0)
            self.replay(source, target)

    def test_abrupt_exit(self):
        source = routine('if i == 0 { return 2 }; xs[0], xs[1] = 4, xs[2]; return j')
        target = self.emit(source)
        result = self.replay(source, target)
        self.assertEqual(result['theorem'], 'ThorEvaluation.direct')
        self.reject(source, target, ('return 2','return 2; xs[0] = 4'), ('xs[2]', 'xs[1]'))
        self.reduce(source, target, """
open ThorEvaluation ThorSemantics
def stopTest (i : Int) (expect : Stop) :=
  let mod := single (operations ((derive false src).getD []))
  let s : World := {vars := [(1,.num i)],cells := [(0,[7,8])],
                    heap := {slots := [(0,⟨0,true⟩)],live := [true]}}
  match bodyOf instruction .checked [mod] 1 mod (word "work") s with
  | (.error e,u) => decide (expect = e ∧ u = s)
  | _ => false
#guard stopTest 0 (.returned [.num 2])
#guard stopTest 1 .trap
""")

    def test_permission(self):
        source = routine('a := xs[1:]; a[0] = 0; return i')
        target = self.emit(source)
        self.replay(source, target)
        for altered in (source.replace('xs:', '#ro xs:'), source.replace('a :=', 'a :>'),
                        source.replace('xs[1:]', 'xs[1:2:3]'),
                        source.replace('return i', 'if i = = j { return 0 }; return i')):
            with self.subTest(altered=altered), self.assertRaises(Outside):
                self.replay(altered, target)

    def test_mutable_bounds(self):
        src = routine('s := xs; k := i; y := s[k:-j]; return y[-1]')
        dst = self.emit(src)
        self.replay(src, dst)
        self.reject(src, dst, ('&(k)', 'k'), ('&(s)', 's'),
                    ('_bound_1 := -(', '_bound_1 := ('),
                    ('_capture_1^)', '_capture_1)'))

    def test_package(self):
        self.dependency()
        pkg = package_tests.Packages.emit(self, 'package main\nimport "stuff" / foo, bar\n'
            'run :: proc(xs: []int,i:int)->int { y := xs[foo(i):]; return y[0] }\nmain :: proc(){}\n')
        r = pkg.replay(*self.engine, evaluation=True)
        self.assertEqual(r['theorem'], 'ThorEvaluation.package')
        self.assertEqual(len(r['files']), 2)
        lean, script = self.engine
        script.write_text('import ThorEvaluation\n' + pkg.definitions() + """
open ThorEvaluation ThorSemantics ThorInput
def importedResult : Bool := Id.run do
  let some b := ThorPackage.read config files | return false
  let modules := b.plans.map unitOf
  let some u := modules.find? (fun item => item.path == word "main.thor") | return false
  let s : World := {vars := [(1,.num (-1))],cells := [(0,[8,2])],
                    heap := {slots := [(0,⟨0,true⟩)],live := [true]}}
  match bodyOf instruction .checked modules 1 u (word "run") s with
  | (.error (.returned [.num value]),t) => return value == 2 && t.trace == [3] ++ word "foo"
  | _ => return false
#guard importedResult
""")
        lean(str(script))

    def test_bounded_aliases(self):
        # Independent Python oracle. Vary both indices, the alias root,
        # subview offset and bounds policy. Test each evaluator separately.
        src = REBIND.replace('i: int', 'i, j: int').replace('rebind(&s,b), s[i]', 'rebind(&s,b), s[j]')
        dst = self.emit(src)
        self.replay(src, dst)
        lean, script = self.engine
        script.write_text('import ThorEvaluation\n' + reader.definitions(src.encode(), dst.encode(), self.source) + """
open ThorEvaluation ThorSemantics
def summary (r : Except Stop Unit × World) : List Int :=
  let tag : Int := match r.1 with
    | .error (.returned [.num n]) => n
    | .error .trap => 1
    | .error .invalid => 2
    | _ => 3
  let calls : Int := if r.2.trace.isEmpty then 0 else
    if r.2.trace == [6] ++ word "rebind" then 1 else 2
  [tag,calls] ++ (r.2.cells.lookup 0).getD [] ++ (r.2.cells.lookup 1).getD []
def casesFor (u : ThorEvaluation.Module) : List (List Int) := Id.run do
  let mut rows := #[]
  let indices : List Int := [-3,-2,-1,0,1,2]
  for engine in [statement,instruction] do
    for policy in [Bounds.checked,.unchecked] do
      for root in [0,1] do
        for base in [0,1,2] do
          for i in indices do
            for j in indices do
              let s : World := {
                vars := [(2,.num i),(3,.num j)]
                heap := {slots := [(0,⟨0,false⟩),(1,⟨root,false⟩)], live := [true,true]}
                spans := [(0,1,2,true),(1,base,2,true)]
                cells := [(0,[10,11,12,13]),(1,[20,21,22,23])]
              }
              let result := bodyOf engine policy [u] 1 u (word "apply") s
              rows := rows.push (summary result)
  return rows.toList
#eval IO.println (reprStr (casesFor (single (operations ((derive false src).getD [])))))
""")
        answers = json.loads(lean(str(script)))
        indices = range(-3, 3)
        cases = list(itertools.product(('source', 'target'), (1, 2), range(2), range(3), indices, indices))
        self.assertEqual(len(answers), len(cases))
        for case, observed in zip(cases, answers):
            engine, failure, root, start, i, j = case
            cells = [[10, 11, 12, 13], [20, 21, 22, 23]]
            result, calls = failure, 0
            if -2 <= i < 2:
                calls = 1
                if -2 <= j < 2:
                    result = cells[root][start + j % 2]
                    cells[0][1 + i % 2] = 0
            self.assertEqual(observed, [result, calls, *cells[0], *cells[1]], (engine, case))

    def test_middle_failure(self):
        # Earlier effects remain. The final call and every store are skipped.
        src = routine('xs[0], xs[1], xs[0] = pick(i), xs[2], pick(j); return 0')
        dst = self.emit(src)
        self.replay(src, dst)
        self.reduce(src, dst, """
open ThorEvaluation ThorSemantics
def middle :=
  let mod := single (operations ((derive false src).getD []))
  let s : World := {vars := [(1,.num 1),(2,.num 2)],cells := [(0,[7,8])],
                    heap := {slots := [(0,⟨0,true⟩)],live := [true]}}
  match bodyOf instruction .checked [mod] 1 mod (word "work") s with
  | (.error .trap,u) => decide (u = {s with trace := [4] ++ word "pick"})
  | _ => false
#guard middle
""")

    def test_minimum(self):
        src = routine('if -i == i { return 1 }; return 0')
        dst = self.emit(src)
        self.replay(src, dst)
        self.reduce(src, dst, """
open ThorEvaluation ThorSemantics
def unary (n : Int) :=
  let mod := single (operations ((derive false src).getD []))
  match bodyOf instruction .checked [mod] 0 mod (word "work") {vars := [(1,.num n)]} with
  | (.error (.returned [.num value]),_) => value
  | _ => -1
#guard unary (-(2^63)) == 1
#guard unary (1-2^63) == 0
#guard unary 0 == 1
""")

    def test_native(self):
        o = base.RustCompilerTests()
        o.setUp()
        self.addCleanup(o.doCleanups)
        src = REBIND.replace('package main', 'package main\nimport "core:fmt"').replace(
            'main :: proc() {}', '''mark :: proc(i: int) -> int { fmt.print(i); return i }
same :: proc(i: int) -> int { if -i == i { return 1 }; return 0 }
main :: proc() {
    fmt.println(same(min(int)),same(min(int)+1))
    a := [3]int{3,4,5}
    b := [2]int{8,9}
    x := apply(a[1:],b[:],-1)
    fmt.println(a,b,x)
    i := 0
    j := -3
    a[i],a[j] = 23,42
    fmt.println(a)
    a[mark(0)],a[mark(1)] = mark(2),mark(3)
    fmt.println(a)
    sub := a[mark(1):mark(2)]
    fmt.println(sub[0])
    if mark(0) == 0 || mark(1) == 1 { fmt.println("stop") }
}''')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                o.compare(src, flags=flags, expected='1 0\n[3, 4, 0] [8, 9] 9\n[42, 4, 0]\n0123[2, 3, 0]\n123\n0stop')


class NativeAliases(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    compare = base.RustCompilerTests.compare

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)

    def test_legal_offsets(self):
        # Exercise only in-range indices on the machine, even in checked
        # builds. The formal matrix separately tests the invalid cases.
        src = REBIND.replace('i: int', 'i, j: int').replace('rebind(&s,b), s[i]', 'rebind(&s,b), s[j]')
        src = src.replace('package main', 'package main\nimport "core:fmt"').replace(
            'main :: proc() {}', '''main :: proc() {
    for root in 0..<2 {
        for start in 0..<3 {
            for i in -2..<2 {
                for j in -2..<2 {
                    a := [4]int{10,11,12,13}
                    b := [4]int{20,21,22,23}
                    v := b[start:start+2]
                    if root == 0 { v = a[start:start+2] }
                    x := apply(a[1:3], v, i, j)
                    fmt.println(x, a, b)
                }
            }
        }
    }
}''')
        expected = []
        for root, start, i, j in itertools.product(range(2), range(3), range(-2, 2), range(-2, 2)):
            a, b = [10, 11, 12, 13], [20, 21, 22, 23]
            x = (a, b)[root][start:start+2][j]
            a[1 + i % 2] = 0
            expected.append(f'{x} {a} {b}')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                self.compare(src, flags=flags, expected='\n'.join(expected))
