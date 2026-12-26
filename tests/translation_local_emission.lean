import ThorLocalEmission

open ThorLocalEmission ThorLocalTyping ThorLocalAccess
open ThorFrontGrammar (tok)
open ThorInput (Bytes)
open ThorFrontInfer (Ty)
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

namespace LocalEmissionTests

def bytes (s : String) : Bytes := s.toUTF8.data.toList.map UInt8.toNat
def lower (s : String) (skip := 0) := compile (bytes s) skip 0 false
def rendered (s : String) (skip := 0) := (lower s skip).bind fun out => ThorFrontLex.decode out.file
def targets (s : String) := (lower s).map fun out => (out.saves,out.defers)

-- The whole file is retained, including label-like text in comments,
-- string literals and another declaration with an identical separator.
example : rendered "n :> 1; x /* > */ :> n > 0; y :> x;" 5 =
    some "n :> 1; x /* > */ := n > 0; y :> x;" := by decide +kernel
example : rendered "/* π */ x ~:> foo(); // > ~\n" =
    some "/* π */ x := foo(); // > ~\n" := by decide +kernel
example : rendered "x~, _, y ~:> pair(), 3;" = some "x, _, y := pair(), 3;" := by decide +kernel
example : rendered "x :> (\"~:>\" == \"~:>\")\n" =
    some "x := (\"~:>\" == \"~:>\")\n" := by decide +kernel
example : rendered "x : int > 2; // tail" = some "x : int = 2; // tail" := by decide +kernel
example : rendered "x: map[int][]^int;" = some "x: map[int][]^int;" := by decide +kernel
example : targets "x~, _, y ~:> pair(), 3;" =
    some ([("x",0),("y",7)],[("x",0),("y",7)]) := by decide +kernel
example : targets "x, y ~:= both();" = some ([("y",3)],[("y",3)]) := by decide +kernel
example : targets "a, b :> pair();" = some ([],[]) := by decide +kernel
example : (lower "x~: int = 1;").isSome = false := by decide +kernel
example : (lower "_~:= pair();").isSome = false := by decide +kernel

-- Wrong byte, width, replacement, duplicate, out-of-order and stray edits.
def apply (es : List ThorFrontParse.Edit) :=
  (ThorLocalEmission.rewrite [tok "a" 0,tok "~" 1,tok ":" 2,tok ">" 3,tok "b" 4] es).map
    (fun ts => ts.map (fun t => (ThorFrontParse.txt t,t.pos)))

example : apply [(1,2,""),(3,4,"=")] = some [("a",0),(":",2),("=",3),("b",4)] := by decide +kernel
example : apply [(0,1,"")] = none := by decide +kernel
example : apply [(1,2,"=")] = none := by decide +kernel
example : apply [(1,3,"")] = none := by decide +kernel
example : apply [(3,4,"")] = none := by decide +kernel
example : apply [(3,4,"==")] = none := by decide +kernel
example : apply [(3,4,"="),(3,4,"=")] = none := by decide +kernel
example : apply [(3,4,"="),(1,2,"")] = none := by decide +kernel
example : apply [(8,9,"")] = none := by decide +kernel
example : (target [tok "x" 0,tok ":" 1,tok ">" 2,tok "1" 3] (tok ";" 4) [] 0 false).isSome =
    false := by decide +kernel

def int := atom "int"
def small := atom "i16"
def slice := Ty.wrap "[]" int
def lib : UnitId := ⟨9,2⟩
def unit : UnitId := ⟨3,5⟩
def env : Scope := ⟨unit,[
  ("i16",(lib,2),.typeOf small), ("int",(lib,1),.typeOf int),
  ("x",localSymbol lib 10 boolean), ("m",localSymbol lib 11 (.mapOf int small)),
  ("p",(lib,3),.function [] [int,boolean]),
  ("both",(lib,4),.function [] [slice,slice]),
  ("tick",(lib,5),.function [] [int])],[]⟩

def inspect (s : String) := do
  let out ← lower s
  let (it,rest) ← target out.code (tok ";" 100) [] 0 true
  guard (rest.length == 1)
  elaborate (rules (bytes s)) accepts env it
def slots (s : String) := (inspect s).map Observation.slots
def newFrame (s : String) := (inspect s).map fun o => o.after.here

example : slots "x, y :> 2, x;" = some [(("x",0),int),(("y",3),boolean)] := by decide +kernel
example : slots "x, y :> 2, x;" ≠ some [(("x",0),int),(("y",3),int)] := by decide +kernel
example : slots "x, y: i16 > 1, 2;" = some [(("x",0),small),(("y",3),small)] := by decide +kernel
example : slots "x, y: i16 > 1, 2;" ≠ slots "x, y :> 1, 2;" := by decide +kernel
example : slots "x, y: i16;" = some [(("x",0),small),(("y",3),small)] := by decide +kernel
example : slots "v, ok :> m[1];" = some [(("v",0),small),(("ok",3),boolean)] := by decide +kernel
example : slots "v := m[1];" = some [(("v",0),small)] := by decide +kernel
example : slots "v, ok, x := p(), tick();" =
    some [(("v",0),int),(("ok",3),boolean),(("x",7),int)] := by decide +kernel
example : slots "a~, b~, _ :> both(), 1;" =
    some [(("a",0),slice),(("b",4),slice),(("_",8),int)] := by decide +kernel
example : newFrame "a~, _, c :> both(), 1;" =
    some [("a",localSymbol unit 0 slice),("c",localSymbol unit 7 int)] := by decide +kernel
example : slots "x :> p();" = none := by decide +kernel
example : slots "x, y :> 2;" = none := by decide +kernel
example : slots "x, x :> p();" = none := by decide +kernel
example : slots "_, _ := p();" = none := by decide +kernel
example : slots "v: i16 > x;" = none := by decide +kernel


-- Model an ambient change after the first call. Only the first owner
-- uses an explicit allocator override. Values 71 and 72 stand for two
-- distinct backing addresses, with no deep-copy equivalence.
def rt : Runtime Nat Nat Nat :=
  ⟨⟨fun _ => 0,fun _ x => x⟩,fun w => w + 8,fun i _ => if i.1 == "a" then some 42 else none⟩
def eval : Eval Nat Nat
  | .form (.op "Call" _ _) [.ref ("both",_)], w => .ok (w*10+1) [71,72]
  | .form (.op "Call" _ _) [.ref ("tick",_)], w => .ok (w*10+2) [w+1]
  | .form (.op "Call" _ _) [.ref ("p",_)], w => .ok (w*10+3) [21,1]
  | .ref ("x",_), w => .ok (w*10+4) [1]
  | _, w => .leave 404 w

def outer : Pending Nat := [(("outer",20),7)]
def simulate (code : String) (edit : Output → Output := id) (run := eval) := do
  let out := edit (← lower code)
  let (t,_) ← target out.code (tok ";" 100) [] 0 false
  let o ← elaborate (rules (bytes code)) accepts env t
  odinRun rt out t o run 0 outer

def duo := "a~, b~, _ :> both(), tick();"
def expected : Effect Nat Nat Nat := .bind 12 [((("a",0),slice),71),((("b",4),slice),72)]
    [(("b",4),8),(("a",0),42),(("outer",20),7)]

example : simulate duo = some expected := by decide +kernel
example : simulate "x, y :> tick(), x;" =
    some (.bind 24 [((("x",0),int),1),((("y",3),boolean),1)] outer) := by decide +kernel
example : simulate "x, y: i16;" =
    some (.bind 0 [((("x",0),small),0),((("y",3),small),0)] outer) := by decide +kernel
example : simulate "_, x, _, b := tick(), p(), tick();" =
    some (.bind 232 [((("x",3),int),21),((("b",9),int),24)] outer) := by decide +kernel
example : simulate "_, x, y := p(), tick();" =
    some (.bind 32 [((("x",3),boolean),1),((("y",6),int),4)] outer) := by decide +kernel
example : simulate "a~, b~, c, d :> both(), tick(), tick();" id
    (fun e w => if w == 1 then .leave 9 (w+10) else eval e w) =
    some (.leave 9 11) := by decide +kernel
example : simulate duo id (fun e w => if w == 1 then .diverge (w+10) else eval e w) =
    some (.diverge 11) := by decide +kernel

-- Deliberately miscompile a well-typed group. Check that the comparison
-- distinguishes changed registration order, a missing allocator, a
-- duplicate evaluation, a dropped effect and swapped result values.
example : simulate duo (fun o => {o with defers := o.defers.reverse}) ≠ some expected := by decide +kernel
example : simulate duo (fun o => {o with saves := o.saves.reverse}) ≠ some expected := by decide +kernel
example : simulate duo (fun o => {o with saves := o.saves.drop 1}) = none := by decide +kernel
example : simulate duo (fun o => {o with defers := o.defers.take 1}) = none := by decide +kernel
example : simulate duo (fun o => {o with saves := [], defers := []}) ≠ some expected := by decide +kernel
example : simulate duo id (fun e w => eval e (w*10+1)) ≠ some expected := by decide +kernel
example : simulate duo id (fun e w => if w == 1 then .ok w [1] else eval e w) ≠ some expected :=
    by decide +kernel
example : simulate duo id (fun e w => if w == 0 then .ok 1 [72,71] else eval e w) ≠ some expected :=
    by decide +kernel
example : simulate duo id (fun _ w => .ok w [1]) = none := by decide +kernel
example : stores rt.values [(("a",0),slice)] [some 3,some 4] = none := by decide +kernel
example : stores rt.values [(("_",0),int),(("v",3),int)] [some 8,some 11] =
    some [((("v",3),int),11)] := by decide +kernel

def batch : Store := [((unit,0),⟨int,.fresh⟩)]
def reenter (life : Life) (past : Ledger) :=
  enterLocal life batch past 9 outer (fun _ => simulate "x := tick();")
example : reenter .persistent (keys .persistent batch) =
    some (.bind 9 [] outer,keys .persistent batch) := by decide +kernel
example : reenter (.activation 3) (keys (.activation 3) batch) = none := by decide +kernel
example : reenter (.activation 4) (keys (.activation 3) batch) =
    some (.bind 2 [((("x",0),int),1)] outer,keys (.activation 4) batch ++ keys (.activation 3) batch) :=
    by decide +kernel
example : enterLocal .persistent batch [] 0 outer
    (fun _ => some (Effect.leave (V := Nat) 1 7)) = some (.leave 1 7,[]) := by decide +kernel

-- Lookup must happen at unwind time, including effects of later defers.
example : unwind (fun w _ => w) (fun w v a => w + v + a)
    [(("b",4),8),(("a",0),42)] 5 = 78 := by decide +kernel

end LocalEmissionTests

