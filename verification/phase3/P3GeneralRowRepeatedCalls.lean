import P3GeneralRowCallerArgsCases
import P3GeneralRowDelivered

namespace Production.Standard.General.History.Origins.Storage.Source.Tests
open Packages.RowResults
open Packages.Calibration (single store)
open RequestTests (host)
open Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 140000000
set_option synthInstance.maxSize 2048

def two := substitute saved "if !push(&list, other) { delete(other) }"
  ("second: [dynamic][]int\n    defer delete(second)\n" ++
   "    if !push(&second, other) { delete(other) }\n" ++
   "    for part in second { delete(part) }")

-- Two possible allocations, independent failures and two element
-- number zero stores, both performed by the same procedure.
theorem separateLists : projected two = some [[],[16],[8],[8,16]] := by decide +kernel

def extra (i : Nat) :=
  let v := "added" ++ toString i
  "    " ++ v ++ " := make([]int, 1)\n    if !push(&list, " ++ v ++ ") { delete(" ++ v ++ ") }\n"

def many := substitute demo "    for entry in list" <|
  String.join ((List.range 8).map extra) ++ "    for entry in list"

-- Evaluate the full-success branch independently. The ninth append
-- cannot be certified as a write into the old eight-row allocation.
def ninth : Option (Nat × List (Nat × Nat)) := do
  let program ← Source.select (store many) host (single many) 1
  let code ← program.plans.getLast?
  let branch ← check program 10 250 code
  let refs := branch.receipt.events.filterMap fun (r,_) =>
    match r.op with
    | some (.relocate w) => (issued r).map (fun v => (w.size,v.size))
    | _ => none
  return (branch.installations.length,refs)

theorem growth : ninth = some (9,[(128,256)]) := by decide +kernel

end Production.Standard.General.History.Origins.Storage.Source.Tests
