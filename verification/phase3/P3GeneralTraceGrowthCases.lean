import P3GeneralTraceRowSource
import P3GeneralRowGrowthCases

namespace Production.Standard.General.History.SourcePlace.Calls.Rows
open PartC Control Lifetime Resolved.Core Resolved.Core.Transfer.Lists Origins.Storage Origins.Storage.Growth
set_option autoImplicit false

open Packages.Calibration (single store)
open RequestTests (host)
open Origins.Storage.Source.Tests (many two)
open Contracts.Rows.Caller
set_option maxRecDepth 50000
set_option maxHeartbeats 180000000
set_option synthInstance.maxSize 2048

-- Read every stored row from the actual successful store, then
-- read the entire old prefix on both sides of a relocation.
def inspectStores (code : List Contracts.Rows.Caller.Op) (events : Origins.Log) :
    Option (Nat × Nat) := do
  let mut writes := 0
  let mut recovered := 0
  for ((r,names),n) in events.zipIdx do
    match r.op with
    | some (.transfer w) =>
      let [(dst,next)] := names | none
      let [a] := r.routes | none
      let site ← r.site
      let some ix ← subscript code site a.localSlot dst | continue
      let (u,_)::_ := events.drop (n+1) | none
      let some (.write block offset 16) := u.op | none
      let i := offset / 16
      guard (i = ix)
      let a ← readAt u.after dst block i next
      guard (u.after.shared.owners.lookup (Production.origin a.allocation.base) = a.epoch ∧ a.epoch = next.owner ∧ a.allocation.base = w.base ∧
        a.allocation.owner = none ∧ a.path = [.backing,.item i,.backing])
      guard ((readAt u.after dst block i w).isNone &&
        (readAt u.before dst block i next).isNone &&
        (readAt u.after dst block (i+1) next).isNone)
      writes := writes + 1
    | some (.relocate old) =>
      let [via] := r.routes | none
      let dst := via.localSlot.declared.1
      let next ← Origins.issued r
      let prev ← Origins.Storage.earlier code n [] events
      let rows := prefixOf prev dst
      for (item,i) in rows.zipIdx do
        let first ← readAt r.before dst old i item
        let later ← readAt r.after dst next i item
        guard (first == later && (readAt r.after dst old i item).isNone &&
          (readAt r.before dst next i item).isNone &&
          (readAt r.after dst next ((i+1)%rows.length) item).isNone)
        recovered := recovered+1
    | _ => pure ()
  return (writes,recovered)

def replayLast (text : String) := do
  let (p,paths) ← replayFiles (store text) host (single text) 1 10 250
  let code ← p.plans.getLast?
  let path ← paths.getLast?
  inspectStores code path.receipt.events

theorem allHeaders : replayLast many = some (9,8) := by decide +kernel

theorem samePosition : replayLast two = some (2,0) := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Rows
