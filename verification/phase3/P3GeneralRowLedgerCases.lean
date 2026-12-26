import P3GeneralRowCoverage
import P3GeneralRowSourceCases

namespace Production.Standard.General.History.Origins.Examples
open PartC Packages.RowResults
open Packages.Calibration (single store)
open RequestTests (host)
open Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 105000000
set_option synthInstance.maxSize 1024

def ledger (text : String) : Option (List Receipt) :=
  checkSource (store text) host (single text) 1 100

def invoices (text : String) : Option (List (Nat × Nat)) := do
  let receipts ← ledger text
  return receipts.map fun (r : Receipt) =>
    let owners := r.events.flatMap Prod.snd
    (owners.length,(owners.map (fun x => x.2.base)).eraseDups.length)

-- Each additional receiver is a new site attached to an existing
-- generation. The second insertion needs no second list allocation.
theorem ledgers :
    invoices demo = some [(6,5),(8,6)] ∧
    invoices saved = some [(7,6),(9,7),(10,7)] ∧
    invoices before = invoices demo := by decide +kernel

-- Remove only the final cleanup from the recorded episode. Independently
-- of the source reader's own release checks, the debt must remain.
def droppedCleanup (text : String) : Option (List Bool) := do
  let .accepted hs plans ← Packages.rowDecision (store text) host (single text) 1 | none
  plans.mapM fun code => do
    let (rows,_) ← replay plans (Contracts.Rows.Caller.invoke hs) 100 code
    let events ← discharged code rows
    let short := events.reverse.eraseP fun x =>
      match x.1.op with
      | some (.release _) => true
      | _ => false
    guard (short.length + 1 == events.length)
    return (discharged code (short.reverse.map Prod.fst)).isSome

theorem missingCleanup :
    droppedCleanup saved = some [false,false,false] ∧
    (ledger (substitute demo "delete(next)" "")).isSome = false ∧
    (ledger (substitute saved "defer delete(list)" "")).isSome = false :=
  by decide +kernel

end Production.Standard.General.History.Origins.Examples
