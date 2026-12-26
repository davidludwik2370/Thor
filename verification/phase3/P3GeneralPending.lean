import P3GeneralSurfaceCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open Resolved.Core.Tests (starts out)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 35000000

-- Keep a witness from the original domain as coverage grows.
-- General combinations of comprehensions still lack a source reading.
def uncovered : Files := [("demo.thor",include_str "comprehensions.thor")]

theorem remaining {a} (ok : a ∈ modes) :
    let old := Extension.active
    let added := reader api requested
    let x := ask uncovered a
    ¬Extension.FixedBy (Extension.next old added) Reviewed.Tests.installed host x ∧
    ¬Extension.FixedBy (Extension.next added old) Reviewed.Tests.installed host x := by
  have all : modes.all (loaded uncovered) := by decide +kernel
  have e : Production.Scope.Entry Reviewed.Tests.installed host
      (ask uncovered a) (input uncovered a) :=
    ⟨of_decide_eq_true (List.all_eq_true.mp all _ ok),store _ _,
      by simp [input,uncovered],trivial⟩
  constructor <;> apply (Extension.pending e).mpr <;> refine ⟨1,?_⟩
  all_goals
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
