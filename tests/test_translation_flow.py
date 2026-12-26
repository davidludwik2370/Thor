"""Core 3. Exercise the two machines against independently computed observations."""
from itertools import product
import json
import unittest

from tests import test_rust_compiler as base
from tests.test_translation_frontend import modules
from tools.check_vet_source import kernel
from tools import translation_coverage as coverage


CASES = r'''
import ThorTypedOccurrence
open ThorTyped ThorTyped.Flow
namespace CheckFlow

def c : Config := {}
def p : Site := ⟨1,2,4⟩
def q : Site := ⟨1,5,7⟩
def u : Site := ⟨1,9,10⟩
def a : Key := ⟨1,1,0⟩
def b : Key := ⟨1,1,1⟩
def f : Key := ⟨2,1,0⟩
def arg : Key := ⟨2,3,0⟩
def dest : Key := ⟨2,3,1⟩
def fnKey : Key := ⟨2,4,0⟩
def unitSig : Interface := ⟨⟨3,1,0⟩,[⟨a,.view true,⟨16,8⟩,none⟩,
  ⟨b,.view true,⟨16,8⟩,none⟩],[f],.unit,⟨0,1⟩,⟨true,true,true⟩⟩
def sig := {unitSig with result := .int,resultLayout := ⟨8,8⟩}
def initial : Input := {
  args := [(a,.slice ⟨⟨0,false⟩,0,3,true⟩),(b,.slice ⟨⟨0,false⟩,1,2,true⟩)]
  memory := {heap := {live := [true]},cells := [(0,[3,5,7])]}
  oracle := fun _ x _ => .returns x }
def alloc : Storage.Policy := fun _ _ _ => .reuse
def move : Storage.Policy := fun _ _ _ => .fresh
def fail : Storage.Policy := fun _ _ _ => .refuse
def src (b : Stmt) (n := 80) (i := initial) (policy := alloc) :=
  path (source c policy) (start b i) n
def dst (b : Instr) (n := 80) (i := initial) (policy := alloc) :=
  path (targetStep c policy) (start b i) n
def emit := compile (lower c)
def returned (s : Sample) : Option Int := match s.final with
  | some (.result (.returned (.num n))) => some n
  | _ => none
def fault (s : Sample) : Option (Site × Fault) := match s.final with
  | some (.result (.stopped p why)) => some (p,why)
  | _ => none
def success (s : Sample) : Bool := match s.final with
  | some (.result (.normal .unit)) => true
  | _ => false
def cells (s : Sample) (root := 0) := (s.state.memory.cells.lookup root).getD []
def word (k : Key) (j : Int) := Source.Expr.index p false (.use k) (.integer j)
def place (k : Key) (j : Int) := Source.Expr.index p true (.use k) (.integer j)
def storeAt (k : Key) (j n : Int) : Stmt :=
  .perform (.set p (place k j) (.integer n))
def put := storeAt a 0
def validU (s : Stmt) := valid c ⟨unitSig,s⟩
def validI (s : Stmt) := valid c ⟨sig,s⟩
def endVal (n : Int) := Stmt.returnVal (.integer n)
def early : Source.Expr := .early (.integer 13)

-- Dead code, jumps crossing boundaries, arity and command effects.
#guard accepts c sig initial && validU .skip && !validI .skip
#guard !validU (.jump true 1)
#guard !validU (.loop 1 (.flag true) (.jump false 2) .skip)
#guard !validU (.loop 1 (.flag false) (.loop 1 (.flag false) .skip .skip) .skip)
#guard !validU (.loop 1 (.flag false) .skip (.jump false 1))
#guard !validU (.loop 1 (.flag false) (.deferAt p (.jump true 1) .skip) .skip)
#guard !validI (.deferAt p (.perform early) (endVal 1))
#guard !validI (.deferAt p (.branch (.flag false) (endVal 4) .skip) (endVal 9))
#guard !validU (.assign p [] [])
#guard !validU (.assign p [place a 0] [])
#guard !validU (.assign p [word a 0] [.integer 1])
#guard !validU (.assign p [place a 0] [.flag true])
#guard !validU (.borrow p 0 a true .skip)
#guard !validU (.borrow p 0 arg false (storeAt arg 0 9))
#guard !validU (.heap p (.take 1 1))
#guard !validU (.heap p (.create 1 [2^63]))
#guard !valid c ⟨{unitSig with effects := {}}, .heap p (.create 1 [2])⟩
#guard !validU (.call p fnKey [arg] [] (endVal 0) dest .skip)
#guard !validU (.call p fnKey [arg,arg] [.integer 1,.integer 2] (endVal 0) dest .skip)
#guard !validU (.call p fnKey [] [] (.returnVal (word a 1)) dest .skip)
#guard !validU (.call p fnKey [] [] .skip dest .skip)
#guard !validU (.call p fnKey [] [] (endVal 0) a .skip)
#guard !validU (.loop 1 (.flag true)
   (.call p fnKey [] [] (.series (.jump true 1) (endVal 0)) dest .skip) .skip)
#guard !admissible c ⟨unitSig,.toPost 1⟩
#guard !admissible c ⟨unitSig,.batch p [.word 0] [.word 0]⟩
#guard !admissible c ⟨sig,.protect p (.snapshot (.word 1)) (.snapshot (.word 2))⟩
#guard !admissible c ⟨unitSig,.invoke p fnKey [] [arg] (.snapshot (.word 1)) dest .nop⟩

-- A snapshot survives two deferred writes in reverse registration order.
def clean : Stmt := .deferAt p (put 11) (.deferAt q (put 22) (.returnVal (word a 0)))
def cleanLog : List Event := [.cleanup q,.write 0 0 22,.cleanup p,.write 0 0 11]
#guard validI clean && admissible c ⟨sig,emit clean⟩
#guard returned (src clean) == some 3 && cells (src clean) == [11,5,7]
#guard (src clean).state.events == cleanLog && (dst (emit clean)).state.events == cleanLog
#guard returned (dst (emit clean)) == some 3
def panicNow : Stmt := .perform (.check u (.flag false))
def aborted : Stmt := .deferAt p (put 11) (.deferAt q panicNow (endVal 2))
#guard validI aborted && fault (src aborted) == some (u,.assertion)
#guard (dst (emit aborted)).state.events == [.cleanup q]
#guard (src (.deferAt p (put 5) panicNow)).state.events == []
#guard (src (.series (endVal 9) clean)).state.events == []
def delayed : Stmt := .branch (.flag false) (.deferAt p (put 9) .skip) .skip
#guard (src delayed).state.events == [] && (dst (visit flip (emit delayed))).state.events == []
def lateRhs : Stmt := .series (.assign p [place a 0,place b 0]
  [.seq (.set p (place a 2) (.integer 4)) (.integer 99), .seq early (.integer 8)]) (endVal 1)
#guard validI lateRhs && returned (src lateRhs) == some 13
#guard (dst (emit lateRhs)).state.events == [.write 0 2 4]
#guard cells (src lateRhs) == [3,5,4]

-- Inner continue targets the outer loop, unwinding both handlers. The
-- inner post is skipped. The outer post sets the guard false.
def cond : Source.Expr := .interval true false (word a 0) (.integer 3) (.integer 3)
def nested (again : Bool) : Stmt :=
  .loop 1 cond (.deferAt p (storeAt b 0 8)
    (.loop 2 (.flag true) (.deferAt q (storeAt b 1 6) (.jump again 1)) (put 44)))
    (put 9)
#guard validU (nested true) && validU (nested false)
#guard success (src (nested true)) && cells (src (nested true)) == [9,8,6]
#guard success (dst (emit (nested false))) && cells (dst (emit (nested false))) == [3,8,6]
#guard (src (nested true)).state.events ==
  [.cleanup q,.write 0 2 6,.cleanup p,.write 0 1 8,.write 0 0 9]
#guard success (src (.loop 0 (.flag false) (put 1) (put 2)))
#guard (src (.loop 0 (.flag false) (put 1) (put 2))).state.events == []
def escaping : Stmt := .series (.loop 5 (.seq early (.flag false)) (put 8) (put 9)) (endVal 1)
#guard validI escaping && returned (src escaping) == some 13
#guard (dst (emit escaping)).state.events == []
#guard (src (forever p) 0).final.isNone && (dst (emit (forever p)) 90).final.isNone
#guard (dst (emit (forever p)) 90).state.events == List.replicate 10 (.cleanup p)
example : Infinite (path (targetStep c move) (start (emit (forever p)) initial)) :=
  (divergence (Contexts.canonical c) move (start (forever p) initial)).mpr (runsForever ..)

-- Enter only after every argument, return only after the callee's handlers.
def useArgs : Stmt := .call p fnKey [a,b]
  [.call p f (word b (-1)), .call q f (word a 0)]
  (.deferAt q .skip (.returnVal (.use a))) dest
  (.branch (.flag true) (.returnVal (.use dest)) (.returnVal (word a 1)))
def callLog : List Event :=
  [.call p f 7,.reply f 7,.call q f 3,.reply f 3,.enter p fnKey [7,3],
   .cleanup q,.leave p fnKey (some 7)]
#guard validI useArgs && returned (src useArgs) == some 7
#guard (src useArgs).state.events == callLog && (dst (visit flip (emit useArgs))).state.events == callLog
#guard returned (dst (visit flip (emit useArgs))) == some 7
def short : Stmt := .call p fnKey [a,b]
  [.call p f (.integer 1),.seq early (.integer 2)] (endVal 5) dest (endVal 0)
#guard validI short && returned (src short) == some 13
#guard (dst (emit short)).state.events == [.call p f 1,.reply f 1]
def trapped (out : Answer) := {initial with oracle := fun _ _ _ => out}
def withHandler := Stmt.deferAt u (put 77) useArgs
#guard fault (src withHandler 80 (trapped .traps)) == some (p,.external)
#guard (dst (emit withHandler) 80 (trapped .spins)).state.events == [.call p f 7]
#guard (match (src withHandler 80 (trapped .spins)).final with
  | some (.result (.diverges .silent)) => true | _ => false)
#guard (match (dst (emit withHandler) 80 (trapped (.streams (fun n => n + 1)))).final with
  | some (.result (.diverges rest)) => rest.prefixEvents 2 == [.output f 1,.output f 2]
  | _ => false)

-- A binding handoff preserves all existing loans. A generation change
-- retires them, even when the replacement contains identical elements.
def sub (w : Bool) (size := 1) : Input :=
  {initial with memory := (ThorHeap.saveView 1 ⟨⟨0,false⟩,1,size,w⟩ initial.memory).2}
def readSub (j : Int) := Stmt.borrow q 1 arg false (.returnVal (word arg j))
def writeSub := Stmt.borrow q 1 arg true (storeAt arg 0 12)
#guard accepts c sig (sub false) && validI (readSub 0) && validU writeSub
#guard returned (src (readSub 0) 80 (sub false)) == some 5
#guard returned (dst (emit (readSub (-1))) 80 (sub true)) == some 5
#guard fault (dst (emit (readSub 1)) 80 (sub true)) == some (p,.bounds)
#guard fault (src (readSub 0) 80 (sub true 0)) == some (p,.bounds)
#guard fault (src (readSub 0) 80 (sub true 3)) == some (q,.undefinedAccess)
#guard fault (dst (emit writeSub) 80 (sub false)) == some (q,.undefinedAccess)
#guard cells (src writeSub 80 (sub true)) == [3,12,7]
#guard cells (dst (emit writeSub) 80 (sub true)) == [3,12,7]
#guard fault (src (.heap p (.release 1 true)) 80 (sub true)) == some (p,.undefinedAccess)
def created (body : Stmt) : Stmt := .series (.heap p (.create 1 [11,22])) (.borrow p 1 arg true body)
def useOld (op : Storage.Op) := created (.series (.heap q op) (.returnVal (word arg (-1))))
def keep := useOld (.give 1 2)
def change := useOld (.take 1 2)
def grow := useOld (.append 1 33)
def rejectGrowth : Storage.Policy := fun site _ _ => if site = q then .refuse else .fresh
#guard validI keep && validI change && validI grow
#guard returned (src keep) == some 22 && returned (dst (emit keep)) == some 22
#guard (src keep).state.events == [.acquire p 1 1 2,.transfer q 1 2 1 1]
#guard fault (src change) == some (p,.undefinedAccess)
#guard fault (dst (emit change)) == some (p,.undefinedAccess)
#guard cells (dst (emit change)) 2 == [11,22]
#guard (dst (emit change)).state.events == [.acquire p 1 1 2,.transfer q 1 2 1 2]
#guard returned (src grow) == some 22 && cells (dst (emit grow)) 1 == [11,22,33]
#guard fault (dst (emit grow) 80 initial move) == some (p,.undefinedAccess)
#guard cells (src grow 80 initial move) 2 == [11,22,33]
#guard fault (src grow 80 initial rejectGrowth) == some (q,.allocation)
#guard (dst (emit grow) 80 initial rejectGrowth).state.events ==
  [.acquire p 1 1 2,.refused q 3]
#guard (src grow 80 initial rejectGrowth).state.memory.heap.alive 1
#guard cells (dst (emit grow) 80 initial rejectGrowth) 1 == [11,22]
#guard (dst (emit grow) 80 initial fail).state.memory == initial.memory
#guard (src grow 80 initial fail).state.events == [.refused p 2]
def cleanup (slot : Nat) := Stmt.heap u (.release slot true)
def safeScope := created (.deferAt p (cleanup 1)
  (.series (.heap q (.give 1 2)) (.deferAt u (cleanup 2) (.returnVal (word arg 0)))))
#guard validI safeScope && returned (src safeScope) == some 11
#guard (dst (emit safeScope)).state.events == [.acquire p 1 1 2,.transfer q 1 2 1 1,
  .cleanup u,.retire u 1,.cleanup p]
#guard fault (src (created (.series (cleanup 1) (cleanup 1)))) == some (u,.undefinedAccess)
#guard fault (src (useOld (.release 1 false))) == some (p,.undefinedAccess)
#guard fault (dst (emit (created (.heap q (.create 1 [0]))))) == some (q,.undefinedAccess)
#guard fault (src (created (.series (.heap q (.give 1 2)) (.heap u (.release 1 false))))) ==
  some (u,.undefinedAccess)
def rebuild := created (.series (cleanup 1)
  (.series (.heap q (.create 1 [11,22])) (.returnVal (word arg 0))))
#guard fault (src rebuild) == some (p,.undefinedAccess)
#guard fault (dst (emit rebuild)) == some (p,.undefinedAccess)
-- A resolved call and its continuation share storage, but never local names.
def crossCall := created (.call p fnKey [] [] (.deferAt u (cleanup 1) (endVal 7))
   dest (.returnVal (word arg 0)))
#guard validI crossCall && fault (src crossCall) == some (p,.undefinedAccess)
#guard (dst (emit crossCall)).state.events == [.acquire p 1 1 2,.enter p fnKey [],
   .cleanup u,.retire u 1,.leave p fnKey (some 7)]

-- Choose only the right-hand occurrence, then choose only the handler.
def decorate (atPos : List Nat) (e : Source.Expr) :=
  if atPos = [2] ∧ e = .integer 0 then Source.Expr.neg (.integer 0) else e
theorem decorateLaw (pos : List Nat) : Contexts.SourceLaw c (decorate pos) := by
  constructor <;> intros <;> unfold decorate <;> split
  all_goals first | rfl | (rename_i h; rw [h.2]; rfl)
example : Contexts.SourceLaw c (Contexts.thor decorate []) :=
  Contexts.nestedSource decorateLaw []
#guard Contexts.thor decorate [] (.choose (.flag true) (.integer 0) (.integer 0)) ==
  .choose (.flag true) (.integer 0) (.neg (.integer 0))
def constantArm := Instr.test (.constant true) (emit (put 32)) (emit (put 49))
def onlyHandler := Instr.header 1 (lower c cond) (emit (put 9))
  (.protect q constantArm (flip constantArm))
def original := Instr.header 1 (lower c cond) (emit (put 9))
  (.protect q constantArm constantArm)
theorem handlerEdit : Patch c onlyHandler original :=
  .header (fun _ => rfl) (fun _ => rfl) (.unchanged ..)
    (.protect (.unchanged ..)
      (.edit ⟨fun pol => (flipLaw c).first pol constantArm,
               fun h => (flipLaw c).type h constantArm, (flipLaw c).exit constantArm⟩
        (.unchanged ..)))
example (i : Input) (pol : Storage.Policy) :
    path (targetStep c pol) (start onlyHandler i) = path (targetStep c pol) (start original i) :=
  Patch.paths (.exec handlerEdit .nil) pol
#guard admissible c ⟨unitSig,onlyHandler⟩ && (dst onlyHandler).state.events ==
  [.write 0 0 32,.cleanup q,.write 0 0 32,.write 0 0 9]

-- All these incorrect translations still type-check.
def swap : Stmt := .assign p [place a 0,place b (-1)] [word b (-1),word a 0]
def interleaved : Instr := .block
  (emit (.perform (.set p (place a 0) (word b (-1)))))
  (emit (.perform (.set p (place b (-1)) (word a 0))))
#guard validU swap && admissible c ⟨unitSig,interleaved⟩
#guard cells (src swap) == [7,5,3] && cells (dst interleaved) == [7,5,7]
def reverseClean := Instr.protect q (.protect p (.snapshot (.word 3)) (emit (put 11))) (emit (put 22))
#guard admissible c ⟨sig,reverseClean⟩ && cells (dst reverseClean) == [22,5,7]
#guard admissible c ⟨unitSig,emit (nested false)⟩ &&
  (src (nested true)).state != (dst (emit (nested false))).state
def loseArg := Instr.invoke p fnKey [.word 7,.word 3] [a,b] (emit (.returnVal (.use a))) dest
  (.snapshot (.slot dest))
#guard admissible c ⟨sig,loseArg⟩ && returned (dst loseArg) == some 7
#guard (dst loseArg).state.events != (src useArgs).state.events
example : (dst (.leaveLoop 1) 1).pending ≠ (src (.jump true 1) 1).pending := by
  intro eq
  change some (Signal.jump false 1) = some (.jump true 1) at eq
  simp at eq
example : (dst (emit (put 3)) 1).state.events ≠ (src .skip 1).state.events := by decide +kernel

-- Indexed effects identify omitted, repeated, and reordered evaluations.
def offset (n : Nat) : Int := match n with
  | 0 | 2 => 0
  | 1 => 1
  | 3 => -1
  | _ => 3
def point (addr : Bool) (n : Nat) := Source.Expr.index p addr
  (.use (if n == 2 || n == 3 then b else a)) (.call p f (.integer (offset n)))
def pair (i j x y : Nat) := Stmt.assign p [point true i,point true j] [point false x,point false y]
def render (s : Sample) : List Int :=
  (if success s then 1 else if fault s == some (p,.bounds) then 2 else 9)::
  (cells s ++ s.state.events.filterMap (fun e => match e with
    | .call _ _ n => some n
    | .write _ j x => some (100+10*(j:Int)+x)
    | _ => none))
def rows := (List.range 5).flatMap fun i => (List.range 5).flatMap fun j =>
  (List.range 5).flatMap fun x => (List.range 5).map fun y =>
    let s := pair i j x y
    if validU s && admissible c ⟨unitSig,emit s⟩
    then [render (src s 1),render (dst (emit s) 1)] else []
-- Independently vary the callee's body and two pending cleanups.
-- Return the original scalar even when a handler writes through its alias.
def external : Input := {initial with oracle := fun _ n _ => match n % 4 with
  | 0 => .returns n
  | 1 => .traps
  | 2 => .spins
  | _ => .streams (fun j => n + j)}
def mark (n : Int) := Stmt.perform (.set q (place arg 0) (.call u f (.integer n)))
def unwindCase (x y z : Int) : Stmt :=
  .series (.heap p (.create 1 [3])) (.call p fnKey [] []
    (.borrow p 1 arg true (.deferAt p (mark (z+12)) (.deferAt q (mark (y+8))
      (.series (mark (x+4)) (.returnVal (word arg 0)))))) dest (.returnVal (.use dest)))
def summary (s : Sample) : List Int :=
  let code : List Int := match s.final with
    | some (.result (.returned (.num n))) => [n]
    | some (.result (.stopped site .external)) => if site == u then [-1] else []
    | some (.result (.diverges .silent)) => [-2]
    | some (.result (.diverges (.productive _ out))) => [-3,out 0,out 1]
    | _ => []
  code ++ cells s 1 ++ s.state.events.map (fun e => match e with
    | .acquire .. => 101
    | .enter .. => 102
    | .cleanup site => if site == q then 103 else 104
    | .call _ _ n => 200+n
    | .reply _ n => 300+n
    | .write _ _ n => 400+n
    | .leave _ _ (some n) => 500+n
    | _ => 0)
def unwinds := (List.range 4).flatMap fun x => (List.range 4).flatMap fun y =>
  (List.range 4).map fun z =>
    let b := unwindCase (Int.ofNat x) (Int.ofNat y) (Int.ofNat z)
    if validI b && admissible c ⟨sig,emit b⟩
    then [summary (src b 80 external),summary (dst (emit b) 80 external)] else []
#eval [rows,unwinds]
end CheckFlow
'''


def reference(indices):
    cells = [3, 5, 7]
    log = []
    saved = []
    for n in indices:
        log.append((0, 1, 0, -1, 3)[n])
        if n == 4:
            return [2, *cells, *log]
        saved.append((0, 1, 1, 2)[n])
    values = [cells[j] for j in saved[2:]]
    for j, x in zip(saved[:2], values):
        log.append(100 + 10 * j + x)
        cells[j] = x
    return [1, *cells, *log]


def cleanup_reference(modes):
    value = 3
    log = [101, 102]  # allocate and enter
    for step, mode in enumerate(modes):
        if step:
            log.append(102 + step)
        n = 4 * (step + 1) + mode
        log.append(200 + n)
        if mode:
            stop = [-3, n, n + 1] if mode == 3 else [-mode]
            return [*stop, value, *log]
        value = n
        log.extend([300 + n, 400 + n])
    return [4, value, *log, 504]


class TypedFlow(unittest.TestCase):
    def test_operations_and_composition(self):
        with kernel(modules('ThorTypedOccurrence')) as (run, script):
            script.write_text(CASES, encoding='utf8')
            output = run(str(script))
        rows, unwinds = json.loads(output)
        self.assertEqual(len(rows), 5 ** 4)
        for positions, row in zip(product(range(5), repeat=4), rows):
            expected = reference(positions)
            with self.subTest(positions=positions):
                self.assertEqual(row, [expected, expected])
        self.assertEqual(len(unwinds), 4 ** 3)
        for modes, row in zip(product(range(4), repeat=3), unwinds):
            expected = cleanup_reference(modes)
            with self.subTest(modes=modes):
                self.assertEqual(row, [expected, expected])

    def test_proof_boundary(self):
        reviewed = coverage.load_review()
        for claim in ('Contexts.replace', 'Batch.once', 'Batch.simultaneous', 'Batch.visible',
                      'Storage.same', 'Storage.noPartialGrowth', 'Storage.savedRange',
                      'Flow.checked', 'Flow.unwind', 'Flow.Patch.preserves',
                      'Flow.step', 'Flow.everyJoin', 'Flow.allPaths', 'Flow.divergence',
                      'Flow.runsForever', 'Flow.correct', 'Flow.anywhere', 'Flow.composed'):
            self.assertIn('ThorTyped.' + claim, reviewed['supporting']['model-helper'])


NATIVE = '''package main
import "core:fmt"

save :: proc(xs: []int) -> int {
    defer xs[0] = 41
    defer xs[-1] = 42
    return xs[0]
}

main :: proc() {
    xs := []int{3, 5, 7}
    ys := xs[1:]
    xs[0], ys[-1] = ys[-1], xs[0]
    fmt.println(xs[0], xs[1], xs[2])
    xs[1], ys[0] = 8, 9
    got := save(xs)
    fmt.println(got, xs[0], xs[1], xs[2])
    for i in 0..<4 {
        defer fmt.println("cleanup", i)
        if i == 0 do continue
        if i == 2 do break
        fmt.println("body", i)
    }
}
'''

EXPECTED = ['7 5 3', '7 41 9 42', 'cleanup 0', 'body 1', 'cleanup 1', 'cleanup 2']


# Only execute the in-range part of the model matrix on the native machine.
# The tag distinguishes operands even when they compute identical indices.
BATCH = '''package main
import "core:fmt"

offset :: proc(k, tag: int, log: ^int) -> int {
    log^ = 10*log^ + tag
    return ([4]int{0, 1, 0, -1})[k]
}

view :: proc(a: []int, k: int) -> []int {
    if k >= 2 do return a[1:]
    return a
}

main :: proc() {
    for i in 0..<4 {
        for j in 0..<4 {
            for x in 0..<4 {
                for y in 0..<4 {
                    a := []int{3, 5, 7}
                    log := 0
                    view(a,i)[offset(i,1,&log)], view(a,j)[offset(j,2,&log)] =
                        view(a,x)[offset(x,3,&log)], view(a,y)[offset(y,4,&log)]
                    fmt.println(log, a[0], a[1], a[2])
                }
            }
        }
    }
}
'''


def batch_output():
    return ['1234 ' + ' '.join(map(str, reference(indices)[1:4]))
            for indices in product(range(4), repeat=4)]


class FlowNative(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)

    def check_modes(self, source, expected):
        self.source.write_text(source, encoding='utf8')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', directory=True, flags=flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines(), expected)

    def test_aliases_and_cleanup(self):
        self.check_modes(NATIVE, EXPECTED)

    def test_ordered_assignments(self):
        self.check_modes(BATCH, batch_output())
