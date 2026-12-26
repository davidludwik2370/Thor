import P3GeneralRowReached
import P3GeneralRowPlacementCases

namespace Production.Standard.General.History.Origins.Storage.Source.Tests
open PartC Packages.RowResults
open Packages.Calibration (single store)
open RequestTests (host)
open Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 2048

def projected (text : String) (depth : Nat := 10) : Option (List (List Nat)) := do
  let (_,branches) ← Source.fromSource (store text) host (single text) 1 depth 100
  return branches.map fun b => b.installations.map fun row => row.2.size

theorem originals : projected demo = some [[],[8]] ∧
    projected saved = some [[],[16],[8,16]] ∧ projected demo 0 = none := by decide +kernel

def swapped (text : String) : String :=
  substitute (substitute text "list: ^[dynamic][]int, data: []int" "data: []int, list: ^[dynamic][]int")
    "push(&list, next)" "push(next, &list)"

theorem formals :
    projected (swapped demo) = some [[],[8]] ∧
    projected (substitute demo "push(&list, next)" "push(next, &list)") = none :=
  by decide +kernel

end Production.Standard.General.History.Origins.Storage.Source.Tests
