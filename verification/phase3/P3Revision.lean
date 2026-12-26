import P3Source
import PhaseTwo
import ThorJoinPlan

namespace Production.Revision
open ThorScalarDelivery
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- A revision contains the literal files. Do not replace an input by a
-- hash equality. The external hash is only for review-change detection.
abbrev SourceTree := List (String × String)

def recognize (files : SourceTree) (path expected : String) : Bool :=
  files.lookup path == some expected

theorem exactText (files path text) :
    recognize files path text = true ↔ files.lookup path = some text := by simp [recognize]

theorem changedIsNotEvidence {files path old fresh} (different : old ≠ fresh)
    (ok : recognize files path old = true) : recognize files path fresh = false := by
  simp [recognize,(exactText ..).mp ok,different]

-- These three tables are themselves generated from the Lean definitions.
theorem commands : recognize sources "rust/src/driver_plan.rs" ThorJoinPlan.rust = true := by
  decide +kernel
theorem delivery : recognize sources "rust/src/delivery_plan.rs" ThorShipPlan.rust = true := by
  decide +kernel
theorem score : recognize sources "rust/src/dispatch_policy.rs" ThorFrontScore.rust = true := by
  decide +kernel

theorem scalar :
    recognize sources "rust/src/scalar.rs" ThorScalarRust.moduleText = true := by
  apply (exactText ..).mpr
  have matchText : sources.lookup "rust/src/scalar.rs" = some ThorScalarRust.shipped := by
    decide +kernel
  rw [matchText, String.toList_inj.mp ThorScalarRust.installed]

-- Re-read the complete generated module before interpreting its command
-- table. Absence of a matching decoder is not a fallback action.
def route (files : SourceTree) (cmd : String) :=
  if recognize files "rust/src/driver_plan.rs" ThorJoinPlan.rust then
    ThorJoinPlan.routes.lookup cmd
  else none

theorem routed (action : ThorShipPlan.Action) :
    route sources (ThorShipPlan.name action) = some (ThorJoinPlan.route action) := by
  simp [route,commands,(ThorJoinPlan.dispatch action).1]

def runScalar (files : SourceTree) (fallback : Fallback) : Fallback :=
  if recognize files "rust/src/scalar.rs" ThorScalarRust.moduleText then
    ThorScalarDriver.start fallback
  else fun _ _ => none

-- The complete, unbounded argument theorem for the closed scalar route.
-- It carries the actual history through publication. No implication for
-- other source grammars or for the caller's selection of this route.
theorem scalarBehavior {width : Nat} (size : 32 ≤ width) (W : Type) (fallback : Fallback) :
    ThorBoundary.Correct (source width W) (target width W) (runScalar sources fallback) := by
  rw [runScalar,scalar]
  exact ThorScalarDriver.production size W fallback

end Production.Revision
