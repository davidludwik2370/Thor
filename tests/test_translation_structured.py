"""Stage 4. Kernel replay, independent traces, mutations and native runs."""
import re
import unittest

from tests import test_rust_compiler as base
from tests import test_translation_input as inputs, test_translation_package as packages
from tools import program_accounting
from tools import translation_input as reader, verify_translation as driver
from tools.translation_sites import Mismatch, Outside


def program(body, result='int'):
    return ('package main\nwork :: proc(x, y: int) -> ' + result +
            ' {\n    ' + body + '\n}\nmain :: proc() {}\n')


LOOP = ('a := x; for a < y { defer a += 1; if a == 0 { continue }; '
        'if a == 3 { break } }; return a')
CHOICE = 'return (x if x < y else (y if x == 0 else 3))'
SWITCH = 'return switch x { case < 3: 0; case >= 7: 1; case: 2 }'
RANGE = 'a := x; for i: int in x..<y { a += i }; return a'
NUMERIC = 'return x ** y + max(**[x,y])'
CAPTURE = ('a := x; for i: int in x..<y { a += i }; '
           'return switch a { case < 3: 2; case: 4 }')
NESTED = 'a := x; for i: int in x..<y { for j: int in x..<i { a += j } }; return a'

PREAMBLE = """
import ThorStructured
open ThorSemantics ThorValues ThorTree ThorSteps
def ctx : Context := ⟨.checked,fun _ _ => stop .rejected, fun w _ _ => w⟩
def effect (n : Nat) := Tree.leaf (.call [n] (.literal [48]))
def localN (i : Nat) := Tree.leaf (.localRef i)
def num (n : Int) := Tree.literal [n]
def put (i : Nat) (x : Tree) := Block.write [.localRef i] x
def plus (x y : Tree) := Tree.op (.add ⟨63,true⟩ false) x y
def inc (i : Nat) := put i (plus (localN i) (num 1))
def outcome (q : State) (d : ThorSteps.Delivery) (expect : Stop) (trace : List Nat := []) :=
  match observe d q with
  | some (.error e,t) => decide (e = expect) && t.trace == trace
  | _ => false
def checkRun (b : Block) (expect : Stop) (d : ThorSteps.Delivery := .direct 1)
    (c : Context := ctx) (trace : List Nat := []) :=
  let q := advance (start (target c d b) {}) 300
  outcome q d expect trace
def ret (n : Int) := Stop.returned [.num n]
"""

ARITH = """
#guard convert true .half false 1 (-25) == .finite false 0 (-24)
#guard convert true .half true 3 (-25) == .finite true 2 (-24)
#guard convert true .half false 65519 0 == .finite false 2047 5
#guard convert true .half false 65520 0 == .infinity false
#guard convert true .single false 16777217 0 == .finite false 8388608 1
#guard convert true .single false 16777219 0 == .finite false 8388610 1
#guard convert true .double false 9007199254740993 0 == .finite false 4503599627370496 1
#guard convert true .double true 1 (-1074) == .finite true 1 (-1074)
#guard convert true .double false 1 1024 == .infinity false
#guard ipow true ⟨7,true⟩ 2 7 == -128
#guard ipow true ⟨7,false⟩ 2 7 == 128
#guard ipow true ⟨63,true⟩ 2 64 == 0
#guard ipow true ⟨127,false⟩ 3 0 == 1
#guard floatPower true ctx.math .half 0 0 == 16
#guard floatPower true ctx.math .single 0 0 == 32
#guard floatPower true ctx.math .double 0 0 == 64
#guard allowed true 12 4 3 && !allowed true 12 4 4 && !allowed true 0 0 (-1)
#guard allowed true 0 0 123
#guard join ⟨2,false,1⟩ ⟨2,true,1⟩ [] [] == none
#guard join ⟨2,false,1⟩ ⟨3,false,1⟩ [2] [3] == none
#guard join ⟨2,true,2⟩ ⟨2,true,2⟩ [1,2] [3] == none
#guard record [none,some (·-·),none,some (·+·)] [5,7] [2,1] == some [3,8]
#guard record [some (·+·)] [1,2] [3] == none
#guard checkRun (.tail (.op (.bytes 6) (.literal [65,66]) (num 3)))
  (.returned ([65,66,65,66,65,66].map Scalar.num)) (.direct 6)
#guard checkRun (.tail (.op (.power ⟨31,true⟩ false) (num 0) (num (-1)))) .trap
#guard checkRun (.tail (.op (.power ⟨31,true⟩ true) (num 0) (num (-1)))) .rejected
#guard checkRun (.tail (.op (.extreme false true) (.literal []) (.literal [])))
  (.returned [.num 0,.num 0]) (.direct 2)
#guard checkRun (.tail (.op (.extreme true false) (.literal []) (.literal []))) .rejected
#guard checkRun (.tail (.op (.interval true false) (num 127) (.literal [0,127]))) (ret 1)
#guard checkRun (.tail (.op (.interval false false) (num 127) (.literal [0,127]))) (ret 0)
"""

FLOW = """
def deferred := Block.later (inc 1) (.leave (num 4))
#guard checkRun deferred (ret 4) (.named [1] false)
#guard checkRun deferred (ret 5) (.named [1] true)
#guard checkRun (.chain (put 1 (num 8)) (.later (inc 1) .naked)) (ret 8) (.named [1] false)
#guard checkRun (.later (.leave .trap) (.leave (num 2))) .trap
#guard checkRun (.later (.leave .trap) (.leave (.op (.power ⟨7,true⟩ true)
  (num 1) (num (-1))))) .rejected
#guard checkRun .nothing .rejected
#guard checkRun (.tail (.pair (num 1) (num 2))) .rejected
#guard checkRun (.loop 1 (num 1) (.loop 2 (num 1) (.jump true 1) (.leave .trap))
  (.leave .trap)) .rejected
def nestedLoop := Block.chain (put 1 (num 0)) (.chain
  (.loop 1 (.op (.relation .lt) (localN 1) (num 4))
     (.loop 2 (num 1) (.later (inc 1) (.jump false 1)) (.leave .trap)) (inc 1))
  (.leave (localN 1)))
#guard checkRun nestedLoop (ret 4)
#guard checkRun (.chain (.enumerate 1 2 4 (num 5) (.jump true 1)) (.tail (num 42))) (ret 42)
#guard checkRun (.enumerate 1 2 4 (num 5) (.jump false 1)) .trap
#guard checkRun (.chain (.range 1 4 (.literal [127,127]) true (put 2 (localN 4)))
    (.tail (localN 2))) (ret 127)
#guard checkRun (.chain (.range 1 4 (.literal [9,0]) false (.leave .trap))
    (.tail (num 3))) (ret 3)
def rejectedCall := {ctx with calls := fun _ _ => stop .limit}
#guard checkRun (.tail (effect 8)) .limit (.direct 1) rejectedCall [1,8]
def spin := start (target ctx (.direct 1) (.loop 0 (num 1) .nothing .nothing)) {}
#guard (observe (.direct 1) (advance spin 510)).isNone
"""

LAZY = """
def events := {ctx with calls := fun name _ => done (name.headD 0)}
def checkEvents (x : Tree) (e : Stop) (ns : List Nat) :=
  checkRun (.tail x) e (.direct 1) events ns
#guard checkEvents (.cond (effect 1) (effect 2) .trap) (ret 2) [1,1,1,2]
#guard checkEvents (.cond (effect 0) .trap (effect 3)) (ret 3) [1,0,1,3]
#guard checkEvents (.switch (effect 5)
  (.arm .lt (effect 7) (effect 8) (.arm .ge (effect 3) .trap .trap))) (ret 8) [1,5,1,7,1,8]
#guard checkEvents (.switch (effect 5) (.arm .ne (effect 5) .skip .trap)) .trap [1,5,1,5]
#guard checkEvents (.op (.interval true false) (effect 1) (.pair (effect 2) (effect 3)))
  (ret 0) [1,1,1,2,1,3]
#guard checkEvents (.op (.has false) (effect 4) (.pair (effect 4) (effect 6)))
  (ret 1) [1,4,1,4,1,6]
#guard project [true,false,true] [2,3,4,0] == some ([2,4],0)
#guard project [true,false] [2,0] == none
#guard project [true] [2,3,0] == none
#guard project [] [1] == some ([],1)
#guard checkEvents (.attempt [true] 0 (.panic 8 false) (.literal [7,0]) .trap) (ret 7) []
#guard checkEvents (.attempt [true] 0 (.panic 8 false) (.literal [7,-1]) .trap) .trap [8,1]
def attempt (status : Nat) (fallback : Tree) := Tree.attempt [false,true] 1 .orElse
  (.pair (effect 3) (.pair (effect 7) (effect status))) fallback
#guard checkEvents (attempt 1 .trap) (ret 7) [1,3,1,7,1,1]
#guard checkEvents (attempt 0 (effect 8)) (ret 8) [1,3,1,7,1,0,1,8]
#guard checkEvents (attempt 0 (.literal [])) .rejected [1,3,1,7,1,0]
#guard checkEvents (.attempt [true] 0 (.panic 49 false) (.literal [3,1]) .trap) .trap [49,2]
#guard checkEvents (.attempt [true] 0 (.panic 49 true) (.literal [3,1]) .trap) .rejected [49,2]
def failure := Tree.attempt [true] 1 (.propagate [1] none) (.literal [3,0]) .trap
#guard checkRun (.chain (put 1 (num 5)) (.later (put 3 (effect 9))
  (.leave (.pair failure .trap)))) (.returned [.num 5,.num 0]) (.direct 2) events [1,9]
def early := Tree.attempt [true] 1 (.propagate [1] (some 2)) (.literal [3,0]) .trap
#guard checkRun (.chain (put 1 (num 4)) (.chain (put 2 (num 1)) (.later (inc 1) (.leave early))))
  (.returned [.num 5,.num 0]) (.named [1,2] true)
def location := ThorInput.Term.subscript 0 (.call [0] (.literal [48]))
def entry : World := {heap := {slots := [(0,⟨0,false⟩)],live := [true]}, spans := [(0,0,1,true)],cells := [(0,[17])]}
def bypass := assignTarget events [location,location] (.switch (effect 1) (.arm .eq (num 1) .skip .trap))
#guard match bypass entry with
  | (.ok (),s) => s.trace == [1,0,1,0,1,1] && s.cells == entry.cells
  | _ => false
"""


class Structured(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    emit = inputs.Operands.emit
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)
        cm = driver.kernel(reader.EVALUATION_MODELS)
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def model(self, checks):
        lean, script = self.engine
        script.write_text(PREAMBLE + checks)
        lean(str(script))

    def replay(self, source, *mutations):
        target = self.emit(source)
        def check(text):
            return reader.replay(source.encode(), text.encode(), self.source, *self.engine, evaluation=True)
        result = check(target)
        self.assertEqual(result['theorem'], 'ThorStructured.checked')
        for before, after in mutations:
            with self.subTest(before=before, after=after):
                changed = target.replace(before, after, 1)
                self.assertNotEqual(changed, target)
                with self.assertRaises(Mismatch):
                    check(changed)

    def test_values(self):
        self.model(ARITH)

    def test_execution(self):
        self.model(FLOW)

    def test_effects(self):
        self.model(LAZY)

    def test_nested_loop(self):
        self.replay(program(LOOP), ('defer ', ''), ('continue', 'break'),
                    ('a < y', 'a <= y'), ('a += 1', 'a += 2'))

    def test_choices(self):
        self.replay(program(CHOICE), ('x < y', 'y < x'), ('(3)', '(4)'), ('(y) : (3)', '(3) : (y)'))

    def test_switch(self):
        self.replay(program(SWITCH), ('< (3)', '<= (3)'), ('>= (7)', '> (7)'),
                    ('(x, int)', '(y, int)'), ('return 2', 'return 1'))

    def test_numeric(self):
        self.replay(program(NUMERIC), ('power(', 'power(0, '), (')(x)', ')(y)'),
                    ('max_array', 'min_array'), ('{x, y}', '{y, x}'), ('[2]', '[1]'))

    def test_implicit(self):
        src = program(SWITCH.removeprefix('return ')).replace('work :: proc', 'work :: fn')
        emitted = self.emit(src)
        salt = re.search(r'__thor_[0-9a-f]{12}_', emitted).group()
        pos = emitted.index('@(private="file")\n' + salt + 'pure_validate')
        end = program_accounting.library_end(emitted, pos, salt)
        self.assertGreater(end, pos)
        self.replay(src, ('return ' + salt + 'switch_', salt + 'switch_'),
                    ('scratch_destroy', 'scratch_init'), ('type_of(x)', 'type_of(y)'),
                    ('when Mode==3', 'when Mode==2'))
        self.replay(program('if x < y { return x }; y ** x').replace('work :: proc', 'work :: fn'))

    def test_derived_execution(self):
        # Reduce the plan obtained from actual input bytes, independently
        # of testing exact text and the two abstract evaluators' equality.
        lean, script = self.engine
        programs = [(LOOP, 0, 10, 4), (CHOICE, 0, -2, -2), (SWITCH, 7, 1, 1),
                    (RANGE, 2, 6, 16), (NUMERIC, 2, 3, 11),
                    (CAPTURE, 2, 6, 4), (NESTED, 2, 6, 18)]
        cases = []
        for body, x, y, expected in programs:
            data = list(program(body).encode())
            cases.append(f'#guard sample {data} ({x}) ({y}) ({expected})')
        script.write_text(PREAMBLE + """
def sample (bs : ThorInput.Bytes) (x y expected : Int) :=
  match ThorStructured.read bs (List.replicate 12 48) with
  | none => false
  | some u =>
    let s : World := {vars := [(0,.num x),(1,.num y)]}
    let q := advance (start (target ctx u.mode u.statement) s) 300
    outcome q u.mode (ret expected)
""" + '\n'.join(cases) + '\n')
        lean(str(script))

    def test_local_helpers(self):
        self.replay(program(CAPTURE), ('&(a)', 'a'), ('capture_0^', 'capture_0'))
        self.replay(program(NESTED), ('_1_end', '_0_end'), ('(int, i)', '(int, y)'))
        self.replay(program('if x > y { return switch y { case < 3: 0; case: 2 } }; return 5'),
                    ('(y, int)', '(x, int)'))
        self.replay(program('a := x; for i: int in x..=y { a += i }; return a'),
                    ('..=', '..<'))

    def test_native_grid(self):
        """Compare model, native observations and separate arithmetic oracles."""
        def visits(x, y):
            # Every reached iteration increments at exit, even on break.
            if x >= y:
                return x
            return 4 if x <= 3 < y else y

        cases = [
            (LOOP, visits),
            (CHOICE, lambda x, y: x if x < y else (y if x == 0 else 3)),
            (SWITCH, lambda x, y: 0 if x < 3 else 1 if x >= 7 else 2),
            (RANGE, lambda x, y: x + sum(range(x, y))),
            (NESTED, lambda x, y: x + sum(sum(range(x, i)) for i in range(x, y))),
            (CAPTURE, lambda x, y: 2 if x + sum(range(x, y)) < 3 else 4),
            (NUMERIC, lambda x, y: x**y + max(x, y)),
        ]
        domain = [(x, y) for x in range(-2, 9) for y in range(6)]
        functions, calls, checks = [], [], []
        for index, (body, oracle) in enumerate(cases):
            functions.append(f'case_{index} :: proc(x, y: int) -> int {{ {body} }}')
            calls.append(f'case_{index}(x,y)')
            values = [oracle(x, y) for x, y in domain]
            checks.append(f'#guard sweep {list(program(body).encode())} {values}')
        lean, script = self.engine
        script.write_text(PREAMBLE + """
def sweep (bs : ThorInput.Bytes) (answers : List Int) :=
  match ThorStructured.read bs (List.replicate 12 48) with
  | none => false
  | some u =>
    let p := target ctx u.mode u.statement
    answers.zipIdx.all fun (expected,i) =>
      let x := Int.ofNat (i / 6) - 2
      let y := Int.ofNat (i % 6)
      let s : World := {vars := [(0,.num x),(1,.num y)]}
      outcome (advance (start p s) 900) u.mode (ret expected)
""" + '\n'.join(checks) + '\n')
        lean(str(script))
        native = ('package main\nimport "core:fmt"\n' + '\n'.join(functions) +
                  '\nmain :: proc() { for x in -2..<9 { for y in 0..<6 { fmt.println(' +
                  ','.join(calls) + ') } } }\n')
        expect = '\n'.join(' '.join(str(oracle(x, y)) for _, oracle in cases) for x, y in domain)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                base.RustCompilerTests.compare(self, native, flags=flags, expected=expect)

    def test_range(self):
        self.replay(program(RANGE), ('..<', '..='), ('(int, y)', '(int, x)'), (' += i', ' += x'))

    def test_named(self):
        self.replay(program('a := x; defer a += 1; r = (a if a != y else y); return', '(r: int)'),
                    ('!=', '=='), ('r =', 'a ='), ('return', 'return a'))

    def test_outside(self):
        for body in ['if x < y { return 2 }', 'x = y; return x',
                     'break; return y', 'return missing', 'return (x if x < y else z)',
                     'if x > y { z := 1 }; return z', 'a := x; a := y; return a',
                     'return switch x {case < 9: 5}', 'return x ** y ** 2']:
            src = program(body).encode()
            with self.subTest(body=body), self.assertRaises(Outside):
                reader.replay(src, src, self.source, *self.engine, evaluation=True)

    def test_package(self):
        pkg = packages.Packages.emit(self, program(SWITCH))
        result = pkg.replay(*self.engine, evaluation=True)
        self.assertEqual(result['theorem'], 'ThorStructured.package_checked')
        pkg.destinations[self.source] = 'different.odin'
        with self.assertRaises(Mismatch):
            pkg.replay(*self.engine, evaluation=True)


NATIVE = '''package main
import "core:fmt"
trace: int
tick :: proc(n: int) -> int { trace = 10*trace + n; return n }
both :: proc(ok: bool) -> (int,int,bool) { tick(1); return 7,8,ok }
bubble :: proc(ok: bool) -> (one,two: int, yes: bool) {
    defer tick(9)
    a,b := both(ok) or_return
    tick(7)
    return a,b,true
}
implicit :: fn(x: int) -> int {
    switch x {
    case < 3: 7
    case < 5: 8
    case: 9
    }
}
named :: proc(x: int) -> (r: int) {
    r = x
    defer tick(6)
    for i: int in x..<5 {
        defer tick(5)
        if i == 1 { continue }
        if i == 3 { return }
        r += i
    }
    return
}
Padded :: struct { _: [2]byte, a: i8, _: bool, b: int }
main :: proc() {
    trace = 0
    n := named(1)
    fmt.println(n,trace)
    trace = 0
    a,b := both(true) or_else (tick(2),tick(3))
    _,v := both(false) or_else (_,tick(4))
    fmt.println(a,b,v,trace)
    trace = 0
    x,y,ok := bubble(false)
    fmt.println(x,y,ok,trace)
    trace = 0
    u,w,yes := bubble(true)
    fmt.println(u,w,yes,trace)
    trace = 0
    for j in 0..<3 {
        a,b = switch j {
        case 1: break
        case: b,a+1
        }
        tick(j+1)
    }
    fmt.println(a,b,trace)
    trace = 0
    selected := tick(3) if tick(1) < tick(2) else tick(4)
    fmt.println(selected, trace)
    trace = 0
    member := tick(2) in [tick(2),tick(3)]
    inside := tick(1) in tick(2)..=tick(3)
    fmt.println(member,inside,trace)
    fmt.println(implicit(1),implicit(3),implicit(6))
    small := i8(2)
    f := f32(2)
    padded := Padded{a=4,b=5}
    padded += Padded{a=2,b=3}
    ns :: [2,3] ++ [1,7]
    repeated :: "ab" * 3
    fmt.println(small ** 7, int(f ** 3), padded.a, padded.b, max(**ns), repeated)
}
'''


class Observations(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    compare = base.RustCompilerTests.compare

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)

    def test_native_order(self):
        expected = ('3 5556\n7 8 4 114\n0 0 false 19\n7 8 true 179\n'
                    '8 9 123\n3 123\ntrue false 223123\n7 8 9\n-128 8 6 8 7 ababab')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                self.compare(NATIVE, flags=flags, expected=expected)
