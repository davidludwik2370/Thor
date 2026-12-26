import P3PackageCases
import P3GeneralPackCases
import P3GeneralSpecialization

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
open Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 90000000

def retained_arm : Files := [("main.thor",include_str "fixtures/retained-arm/main.thor")]
def param_order : Files := [("main.thor",include_str "fixtures/param-order/main.thor")]
def param_branch : Files := [("main.thor",include_str "fixtures/param-branch/main.thor")]
def param_loop : Files := [("main.thor",include_str "fixtures/param-loop/main.thor")]
def param_same : Files := [("main.thor",include_str "fixtures/param-same/main.thor")]

def changedArm := substitute (include_str "fixtures/retained-arm/main.thor")
  "5 { return N }" "5 { return \"wrong\" }"
def pruned_arm : Files := [("main.thor",substitute changedArm
  "emit(4) if first else emit(5)" "emit(4) when true else emit(5)")]

def instances (fs : Files) : Option Nat := do
  let (ds,_) ← elaborate host (input fs .build)
  let keys := ds.flatten.map (·.head.key)
  guard keys.Nodup
  return (keys.filter (fun k => !k.2.isEmpty)).length

theorem pendingArms :
    instances retained_arm = some 2 ∧
    (openMain [("main.thor",changedArm)]).isSome = false ∧
    instances pruned_arm = some 1 ∧
    instances param_order = some 2 ∧
    instances param_loop = some 5 ∧
    instances param_same = some 2 := by decide +kernel

theorem typedSelectors :
    Obligations retained_arm (printed ["4","4"]) ∧
    Obligations param_order (printed ["6","8","7","4","9","6"]) ∧
    Obligations param_branch (printed ["-2","4"]) := by
  refine ⟨fromFiles (n := 1800) ?_ ?_ ?_,fromFiles (n := 1800) ?_ ?_ ?_,
    fromFiles (n := 1800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem recursiveInstances :
    Obligations param_loop (printed ["120","24"]) ∧
    Obligations param_same (printed ["3","2"]) ∧
    Obligations pruned_arm (printed ["4","4"]) := by
  refine ⟨fromFiles (n := 1800) ?_ ?_ ?_,fromFiles (n := 1800) ?_ ?_ ?_,
    fromFiles (n := 1800) ?_ ?_ ?_⟩ <;> decide +kernel

def useStatic (arg : String) : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nf :: proc($n: int) -> int { return n }\n" ++
  "main :: proc() { x := 3; fmt.println(f(" ++ arg ++ ")) }\n")]

theorem wrongStatic :
    (openMain (useStatic "x")).isSome = false ∧
    (openMain (useStatic "false")).isSome = false ∧
    (openMain (useStatic "")).isSome = false ∧
    (openMain (useStatic "3")).isSome = true ∧
    (openMain (useStatic "9223372036854775808")).isSome = false := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
