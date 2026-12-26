import P3DependentProofs
import P3PlaceProofs
import P3PackageCases

namespace Production.Standard.Packages.Dependent
open PartC Calls Flow
open Calibration (trial visit diagnoses)
open Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 55000
set_option maxHeartbeats 60000000

def raw := include_str "fixtures/dependent/main.thor"
def out := ([4,31,5,7,32,9,5,31,6] : List Nat).map fun x => Blocks.newline (BitVec.ofNat 64 x)
def wrong := substitute raw "R=int" "R=bool"
def errorAt (last : Nat) : Cause := ⟨"check","call-type",("/p/main.thor",503,last),[]⟩

-- The marker preceding each call is printed once. Neither inspecting
-- f(x) nor supplying the explicit result type calls the callback again.
theorem delivered : trial raw 150 450 = some out := by decide +kernel
theorem denied : diagnoses wrong = some [errorAt 531] := by decide +kernel
example : (trial wrong 150 450).isNone := by decide +kernel
example : diagnoses (substitute raw "R=int" "bool") = some [errorAt 529] := by decide +kernel
example : trial (substitute raw "R=int" "int") 150 450 = some out := by decide +kernel
example : trial (substitute raw ", R=int" "") 150 450 = some out := by decide +kernel

-- The type slot shows up in reflection, never as a third runtime
-- cell. There are two instances. Explicit and inferred int share one.
def signatures (text : String) : Option (List String × List (String × Nat × String)) := do
  let src ← visit text
  let names := (src.reflection.filter (·.1 == "apply")).map Prod.snd
  let fs := src.code.filter (·.2.head.symbol == "apply")
  let results ← fs.mapM fun (k,f) => do
    let ty ← f.head.result
    pure (k,f.head.params.length,ty.name)
  return (names,results)

example : signatures raw = some (["T","F","R"],
    [("apply(int,proc(int)->int)",2,"int"),("apply(int,proc(int)->bool)",2,"bool")]) :=
  by decide +kernel

-- Unsupported names or type expressions must never create a successful
-- source result. The general diagnostic reader still owns those cases.
def pending (s : String) := (visit s).isNone
example : pending (substitute raw "f(x)))" "f(R)))") := by decide +kernel
example : pending (substitute raw "f(x)))" "f(x,x)))") := by decide +kernel
example : pending (substitute raw "f(x)))" "other(x)))") := by decide +kernel
example : pending (substitute raw "ti.result_type_of" "other.result_type_of") := by decide +kernel
example : pending (substitute raw "R=int" "X=int") := by decide +kernel
example : pending (substitute raw "$R: typeid" "$T: typeid") := by decide +kernel
example : pending (substitute raw "$R: typeid" "$x: typeid") := by decide +kernel

-- Exercise the dependency itself, without letting the function body or
-- an expected type in the caller determine the answer.
def observe (s : String) : Option String := do
  let file ← page (context RequestTests.host (Calibration.single s))
    ⟨"/p","main.thor",ThorInput.word s⟩
  let ds ← declarations [file] []
  let rs ← recipesFor {} false ds
  let f ← rs.lookup "apply"
  let a := Ty.callback ⟨false,[.int],some .bool⟩
  let inst ← specialize f.header [.int,a]
  return (← inst.vars.lookup "R").name

example : observe raw = some "bool" := by decide +kernel
example : observe (substitute raw "$F" "proc(T) -> bool") = some "bool" := by decide +kernel
example : observe (substitute raw "$F" "proc(T) -> int") = none := by decide +kernel
example : observe (substitute raw "f(x)))" "f(x,x)))") = none := by decide +kernel

end Production.Standard.Packages.Dependent
