import P3MapShapes
import P3MapCases
import P3PackageCases

namespace Production.Standard.Calls.Mapping.Boundary
open PartC
open Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 35000000

-- Mark the evaluation of each operand before executing the real
-- arrangement operations. Observe both the effects and the final stack.
def walk (stack history : List (BitVec 64)) :
    List Step → Option (List (BitVec 64) × List (BitVec 64))
  | [] => some (stack,history)
  | .push (.number x)::tail => walk (x::stack) (history ++ [x]) tail
  | .arrange flags::tail => do walk (← Parallel.arrange flags stack) history tail
  | _ => none

def operand (x : BitVec 64) := [Step.push (.number x)]
def checkOrder (keys : List String) (marks : List (BitVec 64)) :=
  (Service.mapOrder (operand 1) (operand 2) (operand 3) keys).bind (walk [99] []) ==
    some ([3,2,1,99],marks)

theorem permutations :
    checkOrder ["jobs","calculate","workers"] [1,2,3] ∧
    checkOrder ["jobs","workers","calculate"] [1,3,2] ∧
    checkOrder ["calculate","jobs","workers"] [2,1,3] ∧
    checkOrder ["calculate","workers","jobs"] [2,3,1] ∧
    checkOrder ["workers","jobs","calculate"] [3,1,2] ∧
    checkOrder ["workers","calculate","jobs"] [3,2,1] := by decide +kernel

def job := (layout "Job" [("left",.int),("right",.int)]).map Ty.record
def boxed := (layout "Box" [("left",.int)]).map Ty.record
def pair := layout "R" [("s",.int),("p",.int)]
def reversed := layout "R" [("s",.bool),("p",.int)]

-- Bind real parameter groups, defaulted parameters and result names.
def resolve (ty : Option Ty) (params : String) (result : Option Ty := none) : Option Contract := do
  let cat : Catalogue := {}
  let text := "calculate :: proc" ++ params ++ " {}"
  let ns ← nodes "/p/f.thor" (ThorFrontResolve.spelling text)
  let [decl,[]] := split ";" ns | none
  let h ← Calls.signature cat false 1 decl
  Mapping.signature cat (← ty) h result

def generic := "(a, b: $T) -> (sum, product: T)"

theorem named : resolve job generic =
    some ⟨true,[.int,.int],[],.record none [("sum",.int),("product",.int)]⟩ := by decide +kernel
theorem overrideNames : resolve job generic (pair.map Ty.record) =
    some ⟨true,[.int,.int],[],.record pair [("s",.int),("p",.int)]⟩ := by decide +kernel
example : resolve job generic (reversed.map Ty.record) = none := by decide +kernel
example : resolve job generic (some .int) = none := by decide +kernel
example : resolve job "(a, b: int) -> (int, int)" =
    some ⟨true,[.int,.int],[],.record none [("v0",.int),("v1",.int)]⟩ := by decide +kernel
example : resolve boxed "(a: int) -> int" = none := by decide +kernel
example : resolve boxed "(x: $T) -> T" =
    boxed.map (fun t => ⟨false,[t],[],.element t⟩) := by decide +kernel
example : resolve boxed "(x: $T, extra := 4) -> T" =
    some ⟨true,[.int],["extra"],.element .int⟩ := by decide +kernel
example : resolve boxed "(x: $T, extra: int) -> T" = none := by decide +kernel
example : resolve (some .int) "(x: int) -> int" (some .bool) = none := by decide +kernel
example : resolve (some .int) "(x: int)" (some .int) = none := by decide +kernel
example : resolve (some (.record ⟨⟨"Empty",0,1,[]⟩,[]⟩)) "()" =
    some ⟨true,[],[],.action⟩ := by decide +kernel

def collision : List Output := [⟨.int,some ("v1",("file",1,3))⟩,⟨.int,none⟩]
example : shape {} collision none = none := by decide +kernel
example : shape {} collision (pair.map Ty.record) =
    some (.record pair [("s",.int),("p",.int)]) := by decide +kernel

-- Do not invent an output type or silently accept unbound actuals.
def missing (arg : String) :=
  (Packages.Calibration.visit (substitute Packages.Parallel.order "a, echo, workers=2" arg)).isNone

theorem unsupported : ["a, nil", "a, echo, workers=true", "a, echo, foo=2",
    "jobs=a, calculate=echo, jobs=a", "a, echo, result_type=bool", "a", "a, 1"].all missing := by
  decide +kernel

end Production.Standard.Calls.Mapping.Boundary
