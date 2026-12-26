import ThorLocalAccess

open ThorLocalAccess ThorLocalTyping
open ThorFrontInfer (Ty)
open ThorInput (Bytes)
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

namespace LocalAccessTests

def int := atom "int"
def slice := Ty.wrap "[]" int
def row := Ty.record "Row" .endArgs
def fixed := Ty.wrap "[3]" row
def rows := Ty.wrap "[]" row
def ptr := Ty.wrap "^" row
def dynamic := Ty.wrap "[dynamic]" row
def table := Ty.mapOf int rows
def members : LayoutOf
  | .record "Row" _, "items" => some slice
  | .record "Row" _, "count" => some int
  | .record "Row" _, "next" => some ptr
  | _,_ => none

def unit : UnitId := ⟨2,4⟩
def lib : UnitId := ⟨5,1⟩
def env : Scope := ⟨unit,[
  ("int",(lib,1),.typeOf int),
  ("x",localSymbol lib 0 int),("w",localSymbol lib 1 slice),
  ("xs",localSymbol lib 2 slice),("rs",localSymbol lib 3 rows),
  ("rows",localSymbol lib 4 fixed),("m",localSymbol lib 5 table),
  ("p",localSymbol lib 6 ptr),("d",localSymbol lib 7 dynamic),
  ("pair",(lib,8),.function [] [int,slice])],[]⟩

def ro := Flow.protect .fresh
def old : Store := [((lib,0),⟨int,.fresh⟩),((lib,1),⟨slice,.fresh⟩),
  ((lib,2),⟨slice,ro⟩),((lib,3),⟨rows,ro⟩),((lib,4),⟨fixed,.fresh⟩),
  ((lib,5),⟨table,.fresh⟩),((lib,6),⟨ptr,.fresh⟩),((lib,7),⟨dynamic,.fresh⟩)]
def bytes (code : String) : Bytes := code.toUTF8.data.toList.map UInt8.toNat
def applyLocal (code : String) (s := env) (st := old) (other : Summaries := fun _ => none) :=
  let raw := bytes code
  readLocal (rules raw) accepts members s st other raw 0 0 false
def access (code x : String) (ps : List Part := []) (use := UseKind.write) :=
  (applyLocal code).map fun (o,b) => useName members o.after (b ++ old) x ps use

-- Keep a failed declaration distinct from a legal binding with a denied write.
example : access "x :> x;" "x" = some false := by decide +kernel
example : access "x :> x;" "x" [] .address = some false := by decide +kernel
example : access "x :> x;" "x" [] .read = some true := by decide +kernel
example : access "x := x;" "x" = some true := by decide +kernel
example : access "x: int;" "x" = some true := by decide +kernel
example : access "x: int = 3;" "x" = some true := by decide +kernel
example : access "x: int > 3;" "x" = some false := by decide +kernel
example : access "x, y: int > 0, x;" "y" = some false := by decide +kernel
example : access "x, y: int > 0, x;" "x" = some false := by decide +kernel
example : access "x, y := 0, x;" "y" = some true := by decide +kernel
example : access "x, y :> 0, x;" "x" [] .read = some true := by decide +kernel
example : access "v ~:> w;" "v" [.index] = some false := by decide +kernel
example : access "v ~:= w;" "v" [.index] = some true := by decide +kernel
example : access "v: []int > w;" "v" [.index] = some false := by decide +kernel
example : access "v :> w;" "w" [.index] = some true := by decide +kernel
example : access "v := (xs);" "v" = none := by decide +kernel
example : access "v: []int = xs;" "v" = none := by decide +kernel
example : access "v :> xs;" "v" [] .mutableArg = some false := by decide +kernel
example : access "v :> xs;" "v" [] .readOnlyArg = some true := by decide +kernel
example : access "v :> xs;" "v" [] .rawData = some false := by decide +kernel
example : access "v :> xs;" "v" [] .writableIteration = some false := by decide +kernel
example : access "_, n := xs, 1;" "n" = some true := by decide +kernel
example : access "v, _ := xs, 1;" "v" = none := by decide +kernel
example : access "v, _ := 1, xs;" "v" = some true := by decide +kernel
example : access "_, n := xs, xs;" "n" = none := by decide +kernel
example : access "v := xs[0];" "v" = some true := by decide +kernel
example : access "v := rs[0];" "v" [.member "count"] = some true := by decide +kernel
example : access "v := rs[0];" "v" [.member "items",.index] = some false := by decide +kernel
example : access "v :> rows;" "v" [.index,.member "count"] = some false := by decide +kernel
example : access "v :> rows;" "v" [.index,.member "items",.index] = some false := by decide +kernel
example : access "v :> rows;" "v" [.index,.member "next",.deref,.member "count"] = some true := by decide +kernel
example : access "v :> d;" "v" [.index,.member "count"] = some true := by decide +kernel
example : access "v :> d;" "v" = some false := by decide +kernel
example : access "v :> p;" "v" [.deref,.member "count"] = some true := by decide +kernel
example : access "v :> p;" "v" = some false := by decide +kernel
example : access "v :> m;" "v" [.index] = some false := by decide +kernel
example : access "v :> m;" "v" [.index,.index] = some true := by decide +kernel
example : access "v, ok := m[1];" "ok" = some true := by decide +kernel
example : access "v :> w;" "v" [.member "absent"] .read = some false := by decide +kernel
example : access "v :> w;" "v" [.deref] .read = some false := by decide +kernel

-- A placeholder summary cannot override the binding of a place.
example : (applyLocal "v := xs;" env old (fun _ => some [.fresh])).isSome = false := by decide +kernel
example : (applyLocal "v := w;" env [] (fun _ => some [.fresh])).isSome = false := by decide +kernel
example : (applyLocal "v := w;" env [((lib,1),⟨int,.fresh⟩)]).isSome = false := by decide +kernel
example : (applyLocal "v, _ := pair();" env old (fun _ => some [.fresh,ro])).isSome = true := by decide +kernel
example : (applyLocal "_, v := pair();" env old (fun _ => some [.fresh,ro])).isSome = false := by decide +kernel
example : (applyLocal "_, v :> pair();" env old (fun _ => some [.fresh,ro])).isSome = true := by decide +kernel
example : (applyLocal "v, _ := pair();" env old (fun _ => some [.fresh])).isSome = false := by decide +kernel
example : (applyLocal "v, _ := pair();" env old (fun _ => some [.fresh,ro,.fresh])).isSome = false := by decide +kernel

-- Shadow the immutable local, then check the frame and the captured
-- reference independently. The initializer still reads the old frame.
def shadow (inner : String) : Option (Bool × Bool × Bool) := do
  let (o,store) ← applyLocal "v :> w;"
  let cap ← capture members o.after (store ++ old) "v" []
  let (i,fresh) ← applyLocal ("      " ++ inner) (enter o.after) (store ++ old)
  return (useName members i.after (fresh ++ store ++ old) "v" [.index] .write,
    useName members o.after (store ++ old) "v" [.index] .write,
    allows members cap [.index] .write)
example : shadow "v := w;" = some (true,false,false) := by decide +kernel
example : shadow "v := v;" = none := by decide +kernel
example : shadow "v :> v;" = some (false,false,false) := by decide +kernel

def batch : Store := [((unit,0),⟨int,ro⟩),((unit,3),⟨slice,ro⟩)]
def prior := keys .persistent batch
example : introduce .persistent batch [] = some prior := by decide +kernel
example : introduce .persistent batch prior = none := by decide +kernel
example : visit .persistent batch prior = some (false,prior) := by decide +kernel
example : visit .persistent batch (prior.take 1) = none := by decide +kernel
example : (visit (.activation 1) batch (keys (.activation 2) batch)).isSome = true := by decide +kernel
example : visit (.activation 2) batch (keys (.activation 2) batch) = none := by decide +kernel
example : introduce (.activation 2) (batch ++ batch) [] = none := by decide +kernel
example : (applyLocal "x, _, y :> x, xs, w;").map (fun r => r.2.map Prod.fst) =
    some [(unit,0),(unit,6)] := by decide +kernel

-- Reject deliberate permission changes: lost slice origins, mistaken
-- deep clones, single-arm replacement, and a forged pointer projection.
def original := Cell.mk rows ro
def copied := Cell.mk row (.copy (.select .slice ro))
def outer := Cell.mk rows (.clone .slice .slice ro)
def inner : List Part := [.member "items",.index]
def refresh := Action.store [.member "items"] .fresh
def modify := Action.use inner .write
def replay (c : Cell) (ops : List Action) := (trace members c ops).isSome
example : replay copied [.use [.member "count"] .write,modify] = false := by decide +kernel
example : replay copied [refresh,modify] = true := by decide +kernel
example : replay copied [refresh,.merge copied.flow,modify] = false := by decide +kernel
example : replay copied [.merge .fresh,modify] = false := by decide +kernel
example : replay copied [.store [.member "items"] ro] = false := by decide +kernel
example : replay original [.store [.index,.member "items"] .fresh] = false := by decide +kernel
example : replay outer [.use [.index,.member "count"] .write] = true := by decide +kernel
example : replay outer [.use (.index::inner) .write] = false := by decide +kernel
example : replay outer [.store [.index,.member "items"] .fresh,.use (.index::inner) .write] =
    false := by decide +kernel
example : replay original [.use [.index,.member "next",.deref,.member "items",.index] .write,
    .merge .fresh,.use [.index] .address] = false := by decide +kernel
example : replay ⟨ptr,ro⟩ [.store [.deref] .fresh,.use [.deref] .write] = true := by decide +kernel
example : replay ⟨ptr,ro⟩ [.store [.deref] .fresh,.use [] .write] = false := by decide +kernel
example : replay ⟨ptr,.protect (.clone .pointer .slice ro)⟩ [.use (.deref::inner) .write] =
    false := by decide +kernel
example : replay ⟨table,ro⟩ [.store [.index] .fresh] = false := by decide +kernel
example : replay ⟨table,.copy ro⟩ [.store [.index] .fresh] = true := by decide +kernel
example : canBind false rows (.view .fixed ro) = false := by decide +kernel
example : canBind false rows (.view .fixed (.copy ro)) = true := by decide +kernel
example : canBind false rows (.view .slice (.copy (.view .slice ro))) = false := by decide +kernel
example : allows members ⟨.nominal "S" slice,ro⟩ [] .mutableArg = false := by decide +kernel
example : allows members ⟨.nominal "A" fixed,ro⟩ [.index,.member "items"] .mutableArg =
    false := by decide +kernel
example : replay ⟨int,.fresh⟩ [.use [.deref] .write] = false := by decide +kernel


-- Parse the target separately, so a missing projection cannot pass
-- simply because the classifier was handed a correct list of steps.
def exprAccess (decl target : String) (use := UseKind.write) : Option Bool := do
  let (o,store) ← applyLocal decl
  let raw := bytes (target ++ ";")
  let ts ← ThorFrontLex.scan raw 0
  let (tree,tail) ← ThorFrontParse.expression (ThorFrontParse.join ts)
  guard (tail.map ThorFrontParse.txt == [";"])
  guard (place (operand tree)).isSome
  return permits members o.after (store ++ old) tree use

example : exprAccess "v :> rows;" "v" = some false := by decide +kernel
example : exprAccess "v :> rows;" "v[1].items[0]" = some false := by decide +kernel
example : exprAccess "v :> rows;" "(v[1]).items" .address = some false := by decide +kernel
example : exprAccess "v :> rows;" "v[1].items" .read = some true := by decide +kernel
example : exprAccess "v :> rows;" "v[1].items" .mutableArg = some false := by decide +kernel
example : exprAccess "v :> rows;" "v[1].items" .readOnlyArg = some true := by decide +kernel
example : exprAccess "v :> rows;" "v[1].next^.items[0]" = some true := by decide +kernel
example : exprAccess "v :> rows;" "v[1].next" = some false := by decide +kernel
example : exprAccess "v := rows;" "v[1].items[0]" = some true := by decide +kernel
example : exprAccess "v := rs[0];" "v.items[0]" = some false := by decide +kernel
example : exprAccess "v := rs[0];" "v.count" = some true := by decide +kernel
example : exprAccess "v :> m;" "v[1]" = some false := by decide +kernel
example : exprAccess "v :> m;" "v[1][0].count" = some true := by decide +kernel
example : exprAccess "v :> d;" "v[1].count" = some true := by decide +kernel
example : exprAccess "v :> p;" "v^.count" = some true := by decide +kernel

def nested (third : String) : Option Bool := do
  let (a,s) ← applyLocal "first :> w;"
  let (b,r) ← applyLocal "    second :> first;" a.after (s ++ old)
  let (c,t) ← applyLocal ("            " ++ third) b.after (r ++ s ++ old)
  return useName members c.after (t ++ r ++ s ++ old) "third" [.index] .write
example : nested "third := second;" = none := by decide +kernel
example : nested "third :> second;" = some false := by decide +kernel
example : nested "third := w;" = some true := by decide +kernel

end LocalAccessTests
