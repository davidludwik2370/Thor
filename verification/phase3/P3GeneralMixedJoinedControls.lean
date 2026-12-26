import P3GeneralMixedJoinedCases
import P3GeneralMixedControls
import P3GeneralMixedJoined
namespace Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open General.Reference.ClosedTests (api requested)
open Replay.Accounting
def growthPayment : Option (List Bool) := do
  let r ← Mixed.collect host (input growth .build) 500
  let [_,_,x::_] := r.visits | none
  let edge ← x.frame.later.find? (fun r => match r.op with | some (.relocate _) => true | _ => false)
  let some (.relocate old) := edge.op | none
  let fresh ← Origins.issued edge
  let ledger := [Pure.Debt.mk (Production.origin old.base) ("g",1,2)]
  let carried := [Pure.Debt.mk (Production.origin fresh.base) ("g",1,2)]
  let noAlloc := {edge with after := {edge.after with next := edge.before.next}}
  let missing := {edge with after := {edge.after with shared := {edge.after.shared with owners := []}}}
  return [close ledger [edge] == some carried, (close ledger [noAlloc]).isNone,
    (close [] [missing]).isNone, close ledger x.frame.later == some [],
    (close ledger [edge]) != some ledger]

def checks : Option (List Bool) := do
  let r ← Mixed.collect host (input priorCase .build) 500
  let (x::_)::_ := r.visits | none
  let s ← x.unit.summary
  let f := x.frame
  let [v] := f.inputs | none
  let lost := {v with path := {v.path with epoch := none}}
  return [certified s f,!(certified s {f with inputs := []}),
    !(certified s {f with inputs := [lost]}),!(certified s {f with inputs := [v,v]})]

def brokenBoundary : Option (List Bool) := do
  let p ← Mixed.read host (input nestedCase .build)
  let first::_ := p.plans | none
  let zs := positions p 500 (beginAt p first)
  let i::j::_ := calls zs | none
  let start::_ := zs | none
  let a::rest := zs.drop i | none
  let child::_ := zs.drop j | none
  let u::_ := p.lib.declarations | none
  let repeated := {p with lib := {p.lib with declarations := u::p.lib.declarations}}
  return [(measure zs i).isSome, (measure [a] 0).isNone, (measure (a::start::rest) 0).isNone,
    (measure (child::start::zs.drop (j+1)) 0).isNone, (measure zs zs.length).isNone,
    (implementation repeated u.2.sig.head.key).isNone]

theorem paymentEvidence : growthPayment = some [true,true,true,true,true] := by decide +kernel

theorem inputIdentity : checks = some [true,true,true,true] := by decide +kernel

theorem exitIdentity : brokenBoundary = some [true,true,true,true,true,true] := by decide +kernel

theorem requiresWholeRun : (events badSlot).isNone ∧ (events afterDrain).isNone ∧
    (events (broken src)).isNone ∧ (Mixed.collect host (input nestedCase .build) 9).isNone := by
  decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
