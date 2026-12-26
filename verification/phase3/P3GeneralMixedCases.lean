import P3GeneralMixedCommands
import P3GeneralContractLimits
namespace Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
def src : Files := [("main.thor",include_str "fixtures/contract-mixed-list/main.thor")]
def pair : Files := [("main.thor", include_str "fixtures/contract-mixed-pair/main.thor")]
def growth : Files := [("main.thor", include_str "fixtures/contract-mixed-growth/main.thor")]
def tableCase : Files := [("main.thor", include_str "fixtures/contract-mixed-table/main.thor")]
def priorCase : Files := [("main.thor", include_str "fixtures/contract-mixed-before/main.thor")]

def answers (fs : Files) (fuel : Nat := 400) : Option (List (Flow.Answer × Nat)) := do
  let paths ← review host (input fs .build) fuel
  return paths.map fun r => (r.trace.answer,r.outstanding.length)

theorem tableAndSlots :
    answers tableCase = some [(printed ["12","39"],0)] ∧
    answers pair = some [(printed ["39","12"],0)] := by decide +kernel

-- Distinct outcomes may print the same text. In particular, an
-- allocation refusal after prior output must not erase that prefix.
theorem outcomes :
    answers src = some [(printed [],0),(printed ["12","39"],0)] ∧
    answers priorCase = some [(printed ["12","39"],0),(printed ["12","39"],0)] ∧
    answers growth = some [(printed [],0),(printed ["12","39"],0),(printed ["12","39"],0)] := by
  decide +kernel

-- The same source rule supplies the shared memory observation for
-- all commands. The compiler comparison is a separate question.
def Commands (fs : Files) (expected : List Flow.Answer) :=
  ∀ a ∈ modes, ∀ rest : Flow.Source,
    ∃ b, language Reviewed.Tests.installed (Extension.applyTo (Mixed.reader api requested) rest)
        host (ask fs a) = some ((input fs a).settings host,.valid b) ∧
      Vetting.Safe b.memory ∧
      ∀ o ∈ expected, b.may (Flow.initial [] []) (.finite o.output o.result o.shared)

theorem commands {fs : Files} {expected : List Flow.Answer}
    (nonempty : fs ≠ []) (all : modes.all (loaded fs))
    (found : answers fs = some (expected.map fun o => (o,0))) :
    Commands fs expected := by
  intro a ok rest
  have entry : Production.Scope.Entry Reviewed.Tests.installed host (ask fs a) (input fs a) :=
    ⟨of_decide_eq_true (List.all_eq_true.mp all _ ok),store _ _,by simp [input,nonempty],trivial⟩
  have canon : Reviewed.canonical (input fs a) = input fs .build := by
    simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl <;> rfl
  obtain ⟨rs,reviewed,out⟩ := Option.bind_eq_some_iff.mp found
  rw [← canon] at reviewed
  obtain ⟨b,same,safe,may⟩ := Mixed.duties entry reviewed api requested rest
  refine ⟨b,same,safe,?_⟩
  intro o inside
  have seen : (o,0) ∈ rs.map (fun r => (r.trace.answer,r.outstanding.length)) := by
    rw [Option.some.inj out]
    exact List.mem_map_of_mem (f := fun o => (o,0)) inside
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp seen
  have seenAt : r.trace.answer = o := congrArg Prod.fst eq
  rw [← seenAt]
  exact may r mem

theorem commandCases : Commands src [printed [],printed ["12","39"]] ∧
    Commands pair [printed ["39","12"]] ∧
    Commands priorCase [printed ["12","39"],printed ["12","39"]] ∧
    Commands tableCase [printed ["12","39"]] ∧
    Commands growth [printed [],printed ["12","39"],printed ["12","39"]] := by
  refine ⟨commands ?_ ?_ outcomes.1,commands ?_ ?_ tableAndSlots.2,
    commands ?_ ?_ outcomes.2.1,commands ?_ ?_ tableAndSlots.1,
    commands ?_ ?_ outcomes.2.2⟩ <;> decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
