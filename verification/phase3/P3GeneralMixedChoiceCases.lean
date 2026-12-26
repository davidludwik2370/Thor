import P3GeneralMixedJoinedCases
import P3GeneralMixedControls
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
def alternatives : Files := [("main.thor",include_str "fixtures/contract-mixed-alternatives/main.thor")]
def guards : Files := [("main.thor",include_str "fixtures/contract-mixed-guards/main.thor")]
def combinedFlags : Files := [("main.thor",include_str "fixtures/contract-mixed-cross/main.thor")]

def observedOrigins (fs : Files) : Option (List (List (Nat × Nat))) := do
  let r ← Mixed.collect host (input fs .build) 500
  return r.visits.map fun vs => vs.flatMap fun v => v.frame.outputs.map fun (_,y) =>
    (y.allocation.base.generation,y.allocation.base.offset)

def observedFlags (fs : Files) : Option (List (List (Nat × Bool))) := do
  let r ← Mixed.collect host (input fs .build) 500
  r.visits.mapM fun vs => vs.mapM fun v => do
    let b ← v.frame.flag
    return (v.site.id.serial,b.value)

-- The call at each site runs once. A second projection keeps the
-- same parent generation, with its offset relative to the parent.
theorem chosenOrigins :
    observedOrigins alternatives = some [[(1,8),(1,16),(2,0),(2,8)]] ∧
    answers alternatives = some [(printed ["31","47"],0)] := by
  constructor <;> decide +kernel

theorem chosenOutcomes :
    observedFlags guards = some (List.replicate 4 [(1,false),(4,true)]) ∧
    answers guards = some (List.replicate 4 (printed ["16"],0)) := by
  constructor <;> decide +kernel

-- For each allocator choice the helper decides one actual result.
-- Checking both continuations must not create another observation.
theorem allocatorAndReturn :
    observedFlags combinedFlags = some [[(1,false)],[(1,false)],[(1,true)],[(1,true)]] ∧
    answers combinedFlags = some [(printed ["28"],0),(printed ["28"],0),
      (printed [],0),(printed [],0)] := by
  constructor <;> decide +kernel

theorem choiceCommands : Commands alternatives [printed ["31","47"]] ∧
    Commands guards (List.replicate 4 (printed ["16"])) ∧
    Commands combinedFlags [printed ["28"],printed ["28"],printed [],printed []] :=
  ⟨commands (by decide +kernel) (by decide +kernel) chosenOrigins.2,
   commands (by decide +kernel) (by decide +kernel) chosenOutcomes.2,
   commands (by decide +kernel) (by decide +kernel) allocatorAndReturn.2⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
