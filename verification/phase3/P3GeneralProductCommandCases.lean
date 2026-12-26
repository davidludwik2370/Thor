import P3GeneralProductOrder
import P3GeneralProductTransfers
import P3GeneralProductCommands
namespace Production.Standard.General.History.SourcePlace.Calls.Products.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open General.Reference.ClosedTests (api requested)

set_option synthInstance.maxSize 512

-- All three ordinary actions prepare this same evaluation. These
-- assertions concern execution and the memory obligations, not a
-- prediction of a production diagnostic or an admission decision.
def Commands (fs : Files) (expected : Flow.Answer) :=
  ∀ a ∈ modes,
    Production.Scope.Entry Reviewed.Tests.installed host (ask fs a) (input fs a) ∧
    ∃ r, Describes host (Reviewed.canonical (input fs a)) api requested r ∧
      r.receipt.answer = expected

theorem ordinary {fs : Files} {expected rows}
    (nonempty : fs ≠ []) (all : modes.all (loaded fs))
    (found : observation fs = some (expected,rows)) : Commands fs expected := by
  intro a ok
  have entry : Production.Scope.Entry Reviewed.Tests.installed host (ask fs a) (input fs a) :=
    ⟨of_decide_eq_true (List.all_eq_true.mp all _ ok),Packages.Replay.store _ _,by simp [input,nonempty],trivial⟩
  have canon : Reviewed.canonical (input fs a) = input fs .build := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl <;> rfl
  obtain ⟨r,reviewed,out⟩ := Option.bind_eq_some_iff.mp found
  rw [← canon] at reviewed
  exact ⟨entry,r,(command entry reviewed api requested).1,congrArg Prod.fst (Option.some.inj out)⟩

theorem commandCases :
    Commands splitPack (printed ["31","47"]) ∧ Commands inRecord (printed ["31","47"]) ∧
    Commands fromRecord (printed ["31"]) ∧ Commands handoff (printed ["31","47"]) ∧
    Commands repeated (printed ["31","47","59"]) ∧ Commands throughMove (printed ["31","47"]) ∧
    Commands reversed (printed ["3","2"]) := by
  refine ⟨ordinary ?_ ?_ twoResults,ordinary ?_ ?_ twoFields,ordinary ?_ ?_ equalLeafNames,
    ordinary ?_ ?_ mixedTransfer,ordinary ?_ ?_ separateCalls,ordinary ?_ ?_ onward,
    ordinary ?_ ?_ constructorOrder⟩ <;> decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Products.Tests
