import P3GeneralMixedCases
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
def events (fs : Files) : Option (List (List (Nat × Nat × Nat))) := do
  let r ← Mixed.collect host (input fs .build) 500
  return r.visits.map fun zs => zs.map fun x =>
    (x.site.id.serial,x.site.outer,x.frame.inputs.length)
def nestedCase : Files := [("main.thor",include_str "fixtures/contract-mixed-nested/main.thor")]

def sequenceOfCalls : List (Nat × Nat × Nat) := [(1,0,1),(2,0,2),(3,0,1)]
def recursiveDepths : List (Nat × Nat × Nat) :=
  [(1,0,1),(2,1,1),(3,0,2),(4,0,1),(5,1,1)]

theorem visits :
    events src = some [[],sequenceOfCalls] ∧
    events tableCase = some [sequenceOfCalls] ∧
    events pair = some [[(1,0,2)]] ∧
    events priorCase = some [sequenceOfCalls,sequenceOfCalls] ∧
    events growth = some [[],sequenceOfCalls,sequenceOfCalls] := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem innerCalls : events nestedCase = some [recursiveDepths,recursiveDepths] ∧
    answers nestedCase = some [(printed ["12","39"],0),(printed ["12","39"],0)] := by
  constructor <;> decide +kernel

theorem innerCommands : Commands nestedCase [printed ["12","39"],printed ["12","39"]] :=
  commands (by decide +kernel) (by decide +kernel) innerCalls.2

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
