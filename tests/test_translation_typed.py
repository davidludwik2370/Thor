"""Core 2. Independently type and execute both trees, including bad lowerings."""
import json
import unittest

from tests import test_rust_compiler as base
from tests.test_translation_frontend import modules
from tools import translation_coverage as coverage
from tools.check_vet_source import kernel

CASES = r'''
import ThorTypedResults
open ThorTyped
namespace CheckTyped

def cfg : Config := {}
def small : Config := {word := .w32}
def native : Config := {fromEnd := false}
def unchecked : Config := {checked := false}
def off : Config := {assertions := false}
def p : Site := ⟨1,2,4⟩
def q : Site := ⟨2,2,4⟩
def a : Key := ⟨1,1,0⟩
def b : Key := ⟨1,1,1⟩
def j : Key := ⟨2,1,0⟩
def f : Key := ⟨2,2,1⟩
def g : Key := ⟨2,2,2⟩
def xs : Slot := ⟨a,.view true,⟨16,8⟩,some 3⟩
def ys : Slot := ⟨b,.view false,⟨16,8⟩,none⟩
def scalar : Slot := ⟨j,.int,⟨8,8⟩,none⟩
def sig : Interface := ⟨⟨0,0,0⟩,[xs,ys,scalar],[f,g],.int,⟨8,8⟩,⟨true,true,true⟩⟩
def viewSig := {sig with result := .view true, resultLayout := ⟨16,8⟩}
def w : ThorSemantics.World := {heap := {live := [false,true]}, cells := [(1,[5,8,13,21,34])]}
def view (start size : Nat) (rw : Bool) : Value := .slice ⟨⟨1,false⟩,start,size,rw⟩
def input : Input := ⟨[(a,view 1 3 true),(b,view 2 2 false),(j,.num 2)],w,
  fun k x _ => .returns (if k = f then x else -x)⟩
def acceptsX (x : Value) := accepts cfg sig {input with args := (a,x)::input.args.tail}

-- No successful target or proof object is used to construct source inputs.
#guard sig.ok cfg && accepts cfg sig input
#guard !sig.ok small
#guard !({sig with params := [xs,xs]} : Interface).ok cfg
#guard !({sig with imports := [a]} : Interface).ok cfg
#guard !({sig with imports := [sig.entry]} : Interface).ok cfg
#guard !({sig with resultLayout := ⟨8,4⟩} : Interface).ok cfg
#guard !({sig with params := [{xs with abi := ⟨8,8⟩}]} : Interface).ok cfg
#guard !({sig with params := [{scalar with extent := some 1}]} : Interface).ok cfg
#guard !({sig with result := .place} : Interface).ok cfg
#guard !accepts cfg sig {input with args := input.args.reverse}
#guard !accepts cfg sig {input with args := input.args.tail}
#guard !accepts cfg sig {input with args := input.args ++ [(j,.num 0)]}
#guard !accepts cfg sig {input with memory := {w with heap := {live := [true,false,true]}}}
#guard !accepts cfg sig {input with memory := {w with cells := []}}
#guard !accepts cfg sig {input with memory := {w with cells := [(1,[1,2,3,2^63])]}}
#guard !acceptsX (view 1 2 true)
#guard !acceptsX (view 3 3 true)
#guard !acceptsX (view 1 3 false)
#guard !acceptsX (.slice ⟨⟨1,true⟩,1,3,true⟩)
#guard !acceptsX (.slice ⟨⟨0,false⟩,1,3,true⟩)
#guard !acceptsX (.cell 1 2)
#guard accepts cfg {sig with params := [{xs with extent := some 0}]}
  {input with args := [(a,view 5 0 true)]}
#guard small.fits (-2147483648) && !small.fits 2147483648
#guard small.wrap 2147483648 == -2147483648 && cfg.wrap 2147483648 == 2147483648
#guard cfg.wrap (2^63) == -(2^63)
#guard Source.infer small sig (.integer (-2147483649)) == none
#guard Odin.infer small sig (.word 2147483648) == none

def src (x : Source.Expr) := Source.valid cfg ⟨sig,x⟩
def dst (x : Odin.Term) := Odin.valid cfg ⟨sig,x⟩
def ro := {sig with effects := {reads := true}}
def pick : Source.Expr := .index p false (.use a) (.integer (-1))
def get : Odin.Term := .subscript p true true false (.slot a) (.word (-1))
#guard src pick && dst get
#guard !src (.use ⟨1,1,2⟩)
#guard !dst (.slot ⟨1,1,2⟩)
#guard !src (.index p false (.use a) (.flag false))
#guard !dst (.subscript p true true false (.slot j) (.word 0))
#guard !src (.index ⟨1,4,4⟩ false (.use a) (.integer 0))
#guard !dst (.branch (.constant true) (.word 1) (.slot a))
#guard !src (.choose (.flag true) (.integer 1) (.use b))
#guard !src (.seq (.early (.flag true)) pick)
#guard !dst (.block (.leave (.slot b)) get)
#guard !src (.call p ⟨2,2,0⟩ (.integer 0))
#guard !dst (.apply p ⟨2,2,0⟩ (.word 0))
#guard !src (.fixed p false b 3 0)
#guard !dst (.direct p false false a 2 0)
#guard !src (.fixed p false a 3 (-4))
#guard !dst (.direct p true false a 3 3)
#guard !Source.valid native ⟨sig,.fixed p false a 3 (-1)⟩
#guard !src (.selection (.use j) [⟨.eq,a,none,1⟩] 2)
#guard !dst (.dispatch (.slot j) [⟨j,some (p,a),.eq,1⟩] 2)
#guard !Source.valid cfg ⟨ro,.call p f (.integer 0)⟩
#guard !Odin.valid cfg ⟨ro,.apply p f (.word 0)⟩
#guard !Source.valid cfg ⟨{ro with effects := {}},pick⟩
#guard !Odin.valid cfg ⟨{ro with effects := {}},get⟩
#guard !Source.valid off ⟨sig,.seq (.check p (.integer 0)) pick⟩
#guard !Odin.valid off ⟨sig,.block (.verify p false (.word 0)) get⟩
#guard !src (.seq (.set p (.index p true (.use b) (.integer 0)) (.integer 1)) pick)
#guard !dst (.block (.move p (.subscript p true true true (.slot b) (.word 0)) (.word 1)) get)
#guard !src (.seq (.set p pick (.integer 1)) pick)
#guard !dst (.block (.move p get (.word 1)) get)
#guard !Source.valid cfg ⟨viewSig,.slice p (.use b) .missing .missing⟩
#guard !Odin.valid cfg ⟨viewSig,.section p true true [] (.slot b) .omit .omit⟩
#guard !Source.valid cfg ⟨viewSig,.slice p (.use a) (.flag false) .missing⟩
#guard !src (.seq (.check p (.flag true)) .missing)
#guard (build cfg ⟨sig,.use f⟩).2 == [.invalidExpression]
#guard (build cfg ⟨sig,.flag false⟩).2 == [.wrongResult]
#guard (build small ⟨sig,pick⟩).2 == [.invalidInterface]

def normal (o : Observation) : Option Value :=
  match o.result with | .normal x => some x | _ => none
def stop (o : Observation) : Option (Site × Fault) :=
  match o.result with | .stopped loc why => some (loc,why) | _ => none
def runS (e : Source.Expr) (c := cfg) (i := input) := Source.run c ⟨sig,e⟩ i
def runT (e : Odin.Term) (c := cfg) (i := input) := Odin.run c ⟨sig,e⟩ i

#guard normal (runS pick) == some (.num 21)
#guard normal (runT get) == some (.num 21)
#guard normal (runS (.fixed p false a 3 (-3))) == some (.num 8)
#guard normal (runT (.direct p true false a 3 0)) == some (.num 8)
#guard stop (runS pick native) == some (p,.bounds)
#guard stop (runS pick {native with checked := false}) == some (p,.undefinedAccess)
#guard stop (runS (.index q false (.use a) (.integer 3)) off) == some (q,.bounds)
#guard stop (runS (.index q false (.use a) (.integer (-4))) unchecked) == some (q,.undefinedAccess)
#guard stop (runS (.seq (.check p (.flag false)) pick) unchecked) == some (p,.assertion)
#guard normal (runS (.seq (.check p (.flag false)) pick) off) == some (.num 21)
#guard stop (runS (.seq (.check p (.flag false)) pick) {cfg with typeAssertions := false})
  == some (p,.assertion)
#guard normal (runS (.neg (.integer (-2147483648))) small) == some (.num (-2147483648))

-- Observe storage, not just a return value. The read-only projection shares
-- a generation with the destination. A private register cannot copy its data.
def write : Source.Expr := .set q (.index p true (.use a) (.call p f (.integer (-1))))
  (.call q g (.integer (-55)))
def readAfter : Source.Expr := .index p false (.use b) (.seq write (.integer (-1)))
#guard src readAfter
#guard normal (runS readAfter) == some (.num 55)
#guard (runS readAfter).state.events ==
  [.call p f (-1),.reply f (-1),.call q g (-55),.reply g 55,.write 1 3 55]
#guard (runT (lower cfg readAfter)).state.memory.cells.lookup 1 == some [5,8,13,55,34]
#guard (runS (.set q (.index p true (.use a) (.integer 3)) (.call p f (.integer 2)))).state.events == []
def ret : Source.Expr := .seq (.early pick) (.seq write (.integer 0))
#guard src ret
#guard (match (runS ret).result with | .returned (.num 21) => true | _ => false)
#guard (runS ret).state.events == []
def choose : Source.Expr := .choose (.interval true false (.use j) (.integer 0) (.integer 2))
  pick (.seq write (.integer 0))
#guard src choose && normal (runS choose) == some (.num 21) && (runS choose).state.events == []
def outside : Source.Expr := .interval false true (.integer 0) (.call p f (.integer 2))
  (.call q f (.integer 3))
#guard normal (runS outside) == some (.bit true)
#guard (runS outside).state.events == [.call p f 2,.reply f 2,.call q f 3,.reply f 3]
#guard (runS (.seq (.check p outside) pick) off).state.events == []
def select : Source.Expr := .selection (.call p f (.integer 2))
  [⟨.lt,j,some (q,f),3⟩,⟨.le,j,some (q,f),4⟩,⟨.eq,j,some (p,g),5⟩] 9
#guard src select && normal (runS select) == some (.num 4)
#guard (runS select).state.events == [.call p f 2,.reply f 2,.call q f 2,.reply f 2,.call q f 2,.reply f 2]
#guard normal (runT (lower cfg select)) == some (.num 4)
#guard normal (runS (.selection (.integer 4) [⟨.lt,j,none,1⟩] 7)) == some (.num 7)

-- A first failing, returning or diverging operation bypasses every continuation.
def cut : Source.Expr := .slice q (.use a) (.call p f (.integer 0)) (.call q g (.integer (-2)))
def cutT (order : List ThorIndexProgram.Slot) : Odin.Term := .section q true true order (.slot a)
  (.apply p f (.word 0)) (.apply q g (.word (-2)))
def tv (t : Odin.Term) := Odin.valid cfg ⟨viewSig,t⟩
def env (out : Answer) := {input with oracle := fun _ _ _ => out}
#guard Source.valid cfg ⟨viewSig,cut⟩
#guard tv (cutT [.low,.high]) && tv (cutT [.high,.low])
#guard !tv (cutT [.low,.low,.high]) && !tv (cutT [.high]) && !tv (cutT [])
#guard !tv (.section q true true [.low] (.slot a) .omit .omit)
#guard normal (runS cut) == some (view 1 2 true)
#guard normal (runT (cutT [.high,.low])) == normal (runS cut)
#guard (runT (cutT [.high,.low])).state.events != (runS cut).state.events
#guard stop (runS cut unchecked (env .traps)) == some (p,.external)
#guard (runT (lower cfg cut) cfg (env .traps)).state.events == [.call p f 0]
#guard (match (runS cut cfg (env .spins)).result with | .diverges .silent => true | _ => false)
def trace (o : Observation) (n : Nat) := o.state.events ++
  match o.result with | .diverges t => t.prefixEvents n | _ => []
example (n : Nat) (more : Nat → Int) :
    trace (runT (lower cfg cut) cfg (env (.streams more))) n =
      [.call p f 0] ++ (List.range n).map (fun j => Event.output f (more j)) := by rfl
#guard trace (runS cut cfg (env .spins)) 6 == [.call p f 0]
#guard trace (runS cut cfg (env (.streams (fun j => 3*j)))) 3 ==
  [.call p f 0,.output f 0,.output f 3,.output f 6]

-- Counterexamples to actual refinement, not just comparisons of ASTs.
theorem witness (s : Source.Program) (t : Odin.Program) {α : Type} (observe : Observation → α)
    (legal : accepts cfg s.api input = true)
    (changed : observe (Source.run cfg s input) ≠ observe (Odin.run cfg t input)) :
    ¬ ThorBoundary.Refines Source.meaning Odin.meaning cfg s t := by
  intro refines
  exact changed (congrArg observe (refines.allowed input legal (Odin.run cfg t input) rfl))

theorem callerOK : accepts cfg sig input = true := by decide +kernel
example : ¬ ThorBoundary.Refines Source.meaning Odin.meaning cfg
    ⟨viewSig,cut⟩ ⟨viewSig,cutT [.high,.low]⟩ := by
  apply witness _ _ (fun o => o.state.events) callerOK
  decide +kernel

def unadjusted : Odin.Term := .subscript p true false false (.slot a) (.word (-1))
#guard dst unadjusted && stop (runT unadjusted) == some (p,.bounds)
example : ¬ ThorBoundary.Refines Source.meaning Odin.meaning cfg
    ⟨sig,pick⟩ ⟨sig,unadjusted⟩ := by
  apply witness _ _ stop callerOK
  decide +kernel

def changedEnd := Odin.Term.branch (.between .lt false (.slot j) (.word 0) (.word 2)) get (lower cfg (.seq write (.integer 0)))
#guard dst changedEnd && normal (runT changedEnd) == some (.num 0)
example : ¬ ThorBoundary.Refines Source.meaning Odin.meaning cfg
    ⟨sig,choose⟩ ⟨sig,changedEnd⟩ := by
  apply witness _ _ normal callerOK
  decide +kernel

-- The wrong assertion policy still typechecks. Neither a missing assertion
-- nor a relocated failure is an acceptable translation.
def gated : Source.Expr := .seq (.check p (.flag false)) pick
def guardAt (site : Site) (on : Bool) := Odin.Term.block (.verify site on (.constant false)) get
#guard dst (guardAt q true) && dst (guardAt p false)
example : ¬ ThorBoundary.Refines Source.meaning Odin.meaning cfg
    ⟨sig,gated⟩ ⟨sig,guardAt q true⟩ := by
  apply witness _ _ stop callerOK
  decide +kernel
example : ¬ ThorBoundary.Refines Source.meaning Odin.meaning cfg
    ⟨sig,gated⟩ ⟨sig,guardAt p false⟩ := by
  apply witness _ _ stop callerOK
  decide +kernel

-- Generate a table with a separate Python oracle. Report actual return
-- values, absolute offsets and faults, not equality of the two models.
def render (o : Observation) : Int := match o.result with
  | .normal (.num x) => x
  | .normal (.slice x) => if x.header.root == 1 && !x.header.owner && x.writable
    then (100*x.base+x.size : Nat) else -9
  | .stopped _ .bounds => -1
  | .stopped _ .undefinedAccess => -2
  | _ => -9
def pos (n : Nat) := Int.ofNat n - 5
def bound (n : Nat) : Source.Expr := if n == 10 then .missing else .integer (pos n)
def readCase (n : Nat) : Source.Expr := .index p false (.use a) (.integer (pos n))
def cuts := (List.range 11).flatMap fun l =>
  (List.range 11).map fun r => Source.Expr.slice p (.use a) (bound l) (bound r)
def matrix (c : Config) :=
  ((List.range 10).map readCase ++ cuts).flatMap fun e =>
    [render (runS e c),render (runT (lower c e) c)]
#eval [cfg,unchecked,native,{native with checked := false}].map matrix
end CheckTyped
'''


def reference(from_end, checked):
    values = [8, 13, 21]
    invalid = -1 if checked else -2

    def adjust(index):
        return index + len(values) if from_end and index < 0 else index

    positions = [adjust(i) for i in range(-5, 5)]
    results = [values[i] if 0 <= i < len(values) else invalid for i in positions]
    for start in positions + [0]:
        for stop in positions + [len(values)]:
            results.append((1 + start) * 100 + (stop - start)
                           if 0 <= start <= stop <= len(values) else invalid)
    return results


class TypedLanguages(unittest.TestCase):
    def test_independent_interpreters(self):
        with kernel(modules('ThorTypedResults')) as (run, script):
            script.write_text(CASES, encoding='utf8')
            output = run(str(script))
        tables = json.loads(output)
        self.assertEqual(len(tables), 4)
        for (from_end, checked), table in zip([(True, True), (True, False),
                                               (False, True), (False, False)], tables):
            expected = reference(from_end, checked)
            with self.subTest(from_end=from_end, checked=checked):
                self.assertEqual(table[::2], expected)
                self.assertEqual(table[1::2], expected)

    def test_separate_definitions_and_scope(self):
        for name, other in [('Source', 'Odin'), ('Odin', 'Source')]:
            text = (base.ROOT / f'proofs/ThorTyped{name}.lean').read_text(encoding='utf8')
            self.assertEqual([line for line in text.splitlines() if line.startswith('import ')],
                             ['import ThorTyped'])
            self.assertNotIn(other + '.', text)
            self.assertNotIn('ThorTypedBridge', text)
        reviewed = coverage.load_review()
        for key in ('correct', 'rejection', 'inhabited', 'typing', 'execution', 'ordered', 'Results.both'):
            self.assertIn('ThorTyped.' + key, reviewed['supporting']['model-helper'])


MIXED = '''package main
import "core:fmt"

record :: proc(log: ^int, digit, value: int) -> int {
    log^ = log^ * 10 + digit
    return value
}

main :: proc() {
    array := [5]int{5,8,13,21,34}
    xs := array[1:-1]
    ys := xs[1:]
    log := 0
    xs[record(&log, 1, -1)] = record(&log, 2, 55)
    part := xs[record(&log, 3, -3):record(&log, 4, -1)]
    fmt.println(log, ys[-1], array[-2], part[0], part[-1])
    log = 0
    outside := record(&log, 1, 0) not_in record(&log, 2, 2)..<record(&log, 3, 3)
    fmt.println(log, outside)
    log = 0
    switch record(&log, 1, 2) {
    case < record(&log, 2, 2): fmt.println("wrong")
    case <= record(&log, 3, 2): fmt.println(log)
    case record(&log, 4, 2): fmt.println("wrong")
    case: fmt.println("miss")
    }
}
'''


class MixedNative(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)

    def test_orders_and_aliases(self):
        self.source.write_text(MIXED, encoding='utf8')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', directory=True, flags=flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines(), ['1234 55 55 8 13', '123 true', '123'])
