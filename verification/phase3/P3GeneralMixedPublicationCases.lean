import P3GeneralMixedJoinedCases
import P3GeneralMixedPublication
import P3GeneralMixedJoinedSource
namespace Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open General.Reference.ClosedTests (api requested)
def returned : Files := [("main.thor",include_str "fixtures/contract-mixed-returned/main.thor")]
def movedCase : Files := [("main.thor",include_str "fixtures/contract-mixed-owned/main.thor")]
def projected : Files := [("main.thor",include_str "fixtures/contract-mixed-projected/main.thor")]

-- Record the actual source locations and the observed authority
-- separately. Offsets are in bytes. A view has no owner ticket.
structure OutputInfo where
  generation : Nat
  offset : Nat
  width : Nat
  depth : Nat
  epoch : Option Nat
  owner : Option Nat
  deriving DecidableEq

def published (fs : Files) : Option (List (List OutputInfo)) := do
  let r ← Mixed.collect host (input fs .build) 500
  return r.visits.map fun vs => vs.flatMap fun x => x.frame.outputs.map fun (_,y) =>
    ⟨y.allocation.base.generation,y.allocation.base.offset,y.allocation.size,y.lineage.length,
     y.epoch,y.allocation.owner⟩

theorem viewChain : published returned =
    some (List.replicate 2 [⟨1,8,16,2,some 0,none⟩,⟨1,16,8,5,some 0,none⟩]) := by
  decide +kernel

theorem ownerChain : published movedCase =
    some (List.replicate 2 [⟨1,0,16,1,some 0,some 0⟩,⟨1,0,16,2,some 1,some 1⟩]) := by
  decide +kernel

theorem rowChain : published projected =
    some [[],[⟨1,8,8,3,some 1,none⟩],[⟨1,8,8,3,some 1,none⟩]] := by
  decide +kernel

theorem planCalls :
    events returned = some (List.replicate 2 [(1,0,1),(2,0,1),(3,0,1)]) ∧
    events movedCase = some [[(1,0,0),(3,0,1),(4,0,1)],[(1,0,0),(3,0,1)]] ∧
    events projected = some ([] :: List.replicate 2 [(1,0,1),(2,0,1),(3,0,2),(4,0,1)]) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem returnedAnswers :
    answers returned = some [(printed ["12","39"],0),(printed ["12","39"],0)] ∧
    answers movedCase = some [(printed ["12"],0),(printed ["12"],0)] ∧
    answers projected = some [(printed [],0),(printed ["12","39"],0),(printed ["12","39"],0)] := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem returnedCommands :
    Commands returned [printed ["12","39"],printed ["12","39"]] ∧
    Commands movedCase [printed ["12"],printed ["12"]] ∧
    Commands projected [printed [],printed ["12","39"],printed ["12","39"]] := by
  exact ⟨commands (by decide +kernel) (by decide +kernel) returnedAnswers.1,
    commands (by decide +kernel) (by decide +kernel) returnedAnswers.2.1,
    commands (by decide +kernel) (by decide +kernel) returnedAnswers.2.2⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
