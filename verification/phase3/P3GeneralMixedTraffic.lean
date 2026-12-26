import P3GeneralMixedCases
import P3GeneralMixedFacts
namespace Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def traffic (fs : Files) : Option (List (List (String × Nat × Option Nat × Bool × Nat))) := do
  let rs ← review host (input fs .build) 400
  return rs.map fun r => r.trace.events.filterMap fun (e,_) => do
    let [x] := e.routes | none
    let k ← match e.op with
      | some (.read ..) => some "r"
      | some (.write ..) => some "w"
      | some (.release ..) => some "free"
      | some (.transfer ..) => some "take"
      | some (.relocate ..) => some "grow"
      | _ => none
    return (k,x.allocation.base.generation,x.epoch,x.allocation.mutable,x.lineage.length)

-- Follow the *child* through both calls and a change of backing for
-- the container. The refusal path and the success path differ in which
-- header dies, even though both print the same two values.
def childRoute : Option Bool := do
  let [_,no,yes] ← traffic growth | none
  let links := fun (rs : List (String × Nat × Option Nat × Bool × Nat)) =>
    rs.filter (fun e => e.2.1 == 1 || e.1 == "grow")
  let initial := [("w",1,some 0,true,0),("take",1,some 0,true,0),("r",1,some 1,false,2)]
  let final := [("w",1,some 1,true,2),("r",1,some 1,false,2),("free",1,some 1,true,0)]
  return links no == initial ++ final &&
    links yes == initial ++ [("grow",3,some 0,true,0)] ++ final &&
    no.getLast? == some ("free",3,some 0,true,0) &&
    yes.getLast? == some ("free",12,some 0,true,0)

theorem stillBorrowed : childRoute = some true := by decide +kernel

def retired : Option Bool := do
  let [rs] ← traffic pair | none
  let moves := rs.filter (fun t => t.1 == "take" || t.1 == "free")
  return moves == [("take",2,some 0,true,0),("take",1,some 0,true,0),
    ("free",3,some 0,true,1),("free",2,some 1,true,0),("free",1,some 1,true,0)]

theorem releaseOrder : retired = some true := by decide +kernel

def wrongEpoch : Option Bool := do
  let [_,ok] ← review host (input src .build) 400 | none
  let some (r,_) := ok.trace.events.find? (fun entry =>
    entry.1.routes.any (fun a => a.epoch == some 1 && a.lineage.length == 2)) | none
  let [a] := r.routes | none
  return Recorded.identified r &&
    !Recorded.identified {r with routes := [{a with epoch := some 0}]} &&
    !Recorded.identified {r with routes := []} &&
    !Recorded.identified {r with routes := [a,a]}

theorem stale : wrongEpoch = some true := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
