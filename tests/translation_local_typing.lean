import ThorLocalTyping

open ThorLocalTyping
open ThorFrontInfer (Ty)
open ThorInput (Bytes word)
open ThorLocalSource (atSource)
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

namespace LocalTypingTests

def thisUnit : UnitId := ⟨7,3⟩
def other : UnitId := ⟨8,1⟩
def int := atom "int"
def small := atom "i16"
def text := atom "string"
def point := Ty.nominal "lib:21" int
def bytes (source : String) : Bytes := source.toUTF8.data.toList.map UInt8.toNat
def env : Scope := ⟨thisUnit,[
  ("int",(other,1),.typeOf int),
  ("i16",(other,2),.typeOf small),
  ("byte",(other,3),.typeOf (atom "byte")),
  ("bool",(other,4),.typeOf boolean),
  ("string",(other,5),.typeOf text),
  ("Point",(other,6),.typeOf (atom "u32")),
  ("lib",(other,7),.library [("Point",(other,21),point)]),
  ("x",localSymbol other 0 boolean),
  ("y",localSymbol other 1 small),
  ("pair",(other,8),.function [] [text,boolean]),
  ("N",(other,9),.natural 2),
  ("xs",localSymbol other 10 (.wrap "[]" small)),
  ("table",localSymbol other 11 (.mapOf int text)),
  ("f",(other,12),.function [small] [int]),
  ("other",(other,13),.typeOf (.nominal "lib:25" int)),
  ("item",localSymbol other 14 point),
  ("true",(other,15),.values [.atom "bool" true]),
  ("nil",(other,16),.values [.atom "nil" true])],[]⟩

def read (input : String) (s := env) (skip := 0) (flag := false) :=
  let raw := bytes input
  atBytes (rules raw) accepts s raw skip 0 flag

def slots (input : String) := (read input).map Observation.slots
def trace (input : String) := (read input).map fun o =>
  (uses o).map fun u => (u.occurrence,u.binding.1)

-- A different type for each side makes accidental sequential binding
-- observable even if the spelling is preserved.
example : slots "x, y := 1, x;" = some [(("x",0),int),(("y",3),boolean)] := by decide +kernel
example : trace "x, y := 1, x;" = some [(("x",11),(other,0))] := by decide +kernel
example : slots "x, y :> y, x;" = some [(("x",0),small),(("y",3),boolean)] := by decide +kernel
example : slots "x: int = 3;" = some [(("x",0),int)] := by decide +kernel
example : slots "a, b: i16 > 2, 4;" = some [(("a",0),small),(("b",3),small)] := by decide +kernel
example : slots "a, b: i16;" = some [(("a",0),small),(("b",3),small)] := by decide +kernel
example : slots "a := f(xs[1]) + -2;" = some [(("a",0),int)] := by decide +kernel
example : slots "a: map[int][]^lib.Point;" =
    some [(("a",0),.mapOf int (.wrap "[]" (.wrap "^" point)))] := by decide +kernel
example : trace "a: map[int][]^lib.Point;" =
    some [(("int",7),(other,1)),(("lib",14),(other,7))] := by decide +kernel
example : slots "a: [N][dynamic]byte;" =
    some [(("a",0),.wrap "[2]" (.wrap "[dynamic]" (atom "u8")))] := by decide +kernel


-- Context selects the result count independently of assignment syntax.
example : slots "v := table[1];" = some [(("v",0),text)] := by decide +kernel
example : slots "v, ok :> table[1];" = some [(("v",0),text),(("ok",3),boolean)] := by decide +kernel
example : slots "v, n := table[1], 9;" = some [(("v",0),text),(("n",3),int)] := by decide +kernel
example : slots "α~, _, c~ :> pair(), 9;" =
    some [(("α",0),text),(("_",5),boolean),(("c",8),int)] := by decide +kernel
example : slots "b : byte = 0x2a;" = some [(("b",0),atom "u8")] := by decide +kernel
example : slots "a: [0x10]^byte;" =
    some [(("a",0),.wrap "[16]" (.wrap "^" (atom "u8")))] := by decide +kernel
example : slots "a := ((item));" = some [(("a",0),point)] := by decide +kernel
example : slots "u, v, w := 1.5, 1i, 2j;" =
    some [(("u",0),atom "f64"),(("v",3),atom "complex128"),(("w",6),atom "quaternion256")] :=
  by decide +kernel
example : slots "b, c := true, 1 < 2;" = some [(("b",0),boolean),(("c",3),boolean)] :=
  by decide +kernel
example : slots "s, t := \"ab\", f\"{y}\";" = some [(("s",0),text),(("t",3),text)] := by decide +kernel
example : trace "s := f\"{y} {y}\";" =
    some [(("y",8),(other,1)),(("y",12),(other,1))] := by decide +kernel

-- Every negative typing case first has to be a parsed declaration.
def ill (input : String) (s := env) : Bool :=
  (atSource (bytes input) 0 1 false).isSome && (read input s).isNone

example : ill "a := a;" := by decide +kernel
example : ill "a, b := 3, a;" := by decide +kernel
example : ill "a, a := 3, 4;" := by decide +kernel
example : ill "a := int;" := by decide +kernel
example : ill "a: x = 1;" := by decide +kernel
example : ill "a: missing = 1;" := by decide +kernel
example : ill "a: lib.Missing;" := by decide +kernel
example : ill "a: other = item;" := by decide +kernel
example : ill "a: int = y;" := by decide +kernel
example : ill "a, b: int = 1, true;" := by decide +kernel
example : ill "a, b: int = 1;" := by decide +kernel
example : ill "a, b := pair(), 3;" := by decide +kernel
example : ill "a := pair();" := by decide +kernel
example : ill "a, _ := f(2);" := by decide +kernel
example : ill "a := f(x);" := by decide +kernel
example : ill "a := f();" := by decide +kernel
example : ill "a := xs[x];" := by decide +kernel
example : ill "a := nil;" := by decide +kernel
example : ill "a := f\"{missing}\";" := by decide +kernel
example : ill "a := __thor_interpolation();" := by decide +kernel


example : ill "_, _ := pair();" := by decide +kernel
example : ill "_: int;" := by decide +kernel
example : ill "_, _ :> 2, 3;" := by decide +kernel
example : ill "a, _: int = 2, true;" := by decide +kernel
example : ill "_, a := nil, 1;" := by decide +kernel
example : (read "_, a, _ := 2, y, 4;").map (fun o => o.after.here) =
    some [("a",localSymbol thisUnit 3 small)] := by decide +kernel

-- Distinguish same-frame duplicates from valid inner and sibling
-- shadows. An annotation is looked up BEFORE installing its own name.
def inner : Scope := {env with here := [("x",localSymbol thisUnit 2 int)]}
example : ill "x, a := 5, 2;" inner := by decide +kernel
example : (read "x := x;" (enter inner)).map uses =
    some [⟨("x",5),localSymbol thisUnit 2 int⟩] := by decide +kernel
example : trace "i16: i16 = 1;" = some [(("i16",5),(other,2))] := by decide +kernel
example : ill "q: i16 = 1;" {env with here := [("i16",localSymbol thisUnit 4 int)]} := by decide +kernel
example : ill "q: lib.Point;" {env with here := [("lib",localSymbol thisUnit 4 int)]} := by decide +kernel
example : (read "x: i16 > 1;" (enter inner)).map (fun o => resolve o.after "x") =
    some (some (localSymbol thisUnit 0 small)) := by decide +kernel
example : (read "x: i16 > 1;" (enter inner)).map (fun o => o.after.outer.lookup "x") =
    some (some (localSymbol thisUnit 2 int)) := by decide +kernel
example : (read "x := x;" {env with unit := ⟨7,5⟩}).map (fun o => resolve o.after "x") =
    some (some (localSymbol ⟨7,5⟩ 0 boolean)) := by decide +kernel

-- Thread the frame through two actual trees from the same raw file.
def two (input : String) (skip : Nat) := do
  let raw := bytes input
  let (left,_) ← atSource raw 0 1 false
  let (right,_) ← atSource raw skip 1 true
  run (rules raw) accepts env [left,right]

example : (two "a : i16 > 1; b := a;" 6).map (fun p => p.2.here) = some
    [("b",localSymbol thisUnit 13 small),("a",localSymbol thisUnit 0 small)] := by decide +kernel
example : (two "p := pair; a, b := p();" 5).map (fun p => p.2.here) = some
    [("a",localSymbol thisUnit 11 text),("b",localSymbol thisUnit 14 boolean),
     ("p",localSymbol thisUnit 0 (signature [] [text,boolean]))] := by decide +kernel
example : (two "a := 1; a :> 2;" 5).isNone := by decide +kernel
example : (two "a: int; b: int;" 4).map (fun p => p.2.here) = some
    [("b",localSymbol thisUnit 8 int),("a",localSymbol thisUnit 0 int)] := by decide +kernel

-- Mutating a target to the fresh shadow must fail even when the two
-- symbols have exactly the same type. Exercise the relational layer.
def rhs : Expr := .ref ("x",5)
example : Typed (rules []) env rhs ⟨.values [boolean],[⟨("x",5),localSymbol other 0 boolean⟩]⟩ := by
  apply (inferExact _ _ _ _).mp
  decide +kernel
example : ¬ Typed (rules []) env rhs ⟨.values [boolean],[⟨("x",5),localSymbol thisUnit 0 boolean⟩]⟩ := by
  rw [← inferExact]
  decide +kernel
example : ¬ Layout accepts none [("x",0),("y",3)] [text,boolean]
    [(("x",0),boolean),(("y",3),text)] := by rw [← layoutExact]; decide +kernel
example : ¬ Assignment accepts [("x",0)] (some small) [.natural 4] [(("x",0),int)] := by
  rw [← assignExact]
  decide +kernel

end LocalTypingTests

namespace LocalTypingTests
example : slots "s := 3 * \"x\";" = some [(("s",0),text)] := by decide +kernel
example : slots "s := \"x\" * 2;" = some [(("s",0),text)] := by decide +kernel
example : slots "p := 2 ** 3;" = some [(("p",0),int)] := by decide +kernel
example : (read "p := a ++ b;" {env with here :=
    [("a",localSymbol other 2 (.wrap "[2]" int)),("b",localSymbol other 3 (.wrap "[3]" int))]}).map
    Observation.slots = some [(("p",0),.wrap "[5]" int)] := by decide +kernel
example : ill "z := table[1];" {env with here := [("table",localSymbol thisUnit 2 int)]} :=
  by decide +kernel
example : ill "q: [y]int;" := by decide +kernel
example : ill "x := 1; " {env with here := [("x",localSymbol thisUnit 2 int)]} := by decide +kernel

-- Connect a lexical derivation directly to the typed result without
-- assuming the parse tree. The semicolon is still present for the
-- next statement, and neither tail mode can change the old binder.
open ThorFrontGrammar ThorLocalSource
def writtenX := [tok "x" 0,tok ":" 2,tok ">" 3,tok "x" 5]
def selfRaw := ThorInput.word "x :> x;"
theorem selfLex : Source selfRaw 0 (writtenX ++ [tok ";" 6]) := by
  let tokens := writtenX ++ [tok ";" 6]
  refine ⟨by decide,⟨Nat.le_refl 0,.done rfl⟩,tokens,tokens,?_,groupedAll tokens,linesAll selfRaw 0 _⟩
  change Lexical selfRaw 0 [] [] .code (writtenX ++ [tok ";" 6])
  unfold selfRaw ThorInput.word
  repeat first
    | apply Lexical.endCode
    | refine Lexical.whitespace (by decide) ?_
    | refine Lexical.wordByte (by simp [ordinary]) (by decide) ?_
    | refine Lexical.symbol (by simp [ordinary]) (by decide) (by decide) ?_

example (n flag) :
    (atBytes (rules selfRaw) accepts env selfRaw 0 n flag).map (fun o => (o.slots,uses o)) =
      some ([(("x",0),boolean)],[⟨("x",5),localSymbol other 0 boolean⟩]) := by
  have written : Written writtenX := by
    apply Written.inferred (xs := [tok "x" 5]) (.last (.plain (tok "x" 0) (by decide)) 2)
      3 ">" (by constructor; decide) (.inr rfl)
    exact .one (.scalar ⟨by constructor <;> decide,by decide,_,.ref (by decide)⟩)
  obtain ⟨g,ty,sep,vs,last,_,_,h⟩ := fromSource (before := []) (tail := []) selfLex written
    (.semi 6) (rules selfRaw) accepts env
  have eq := ((h n flag).1.trans (h 0 false).1.symm)
  change atSource selfRaw 0 (n+1) flag = atSource selfRaw 0 1 false at eq
  unfold atBytes
  rw [eq]
  decide +kernel

end LocalTypingTests
