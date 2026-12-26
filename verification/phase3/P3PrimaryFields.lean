import P3Primary

/- A small parallel worksheet for the settled part. These are an exact
   factor of the existing target, not additional assumptions in Correct.
   The goal of each field is a proposition on an already fixed toolchain. -/
namespace Production.Standard.Primary
open PartC Reviewed
set_option autoImplicit false

def Positive (t : Tools) (action : ThorShipPlan.Action) :=
  ∀ a x c opt b, Schedule.Fair a.choices →
    (∀ extra, standard t.equipment extra a.platform x = some (opt,.valid b)) →
    Client.Request x c action → Duty t a x c opt (.valid b)

def Negative (t : Tools) (action : ThorShipPlan.Action) :=
  ∀ a x c opt reason ds, Schedule.Fair a.choices →
    (∀ extra, standard t.equipment extra a.platform x = some (opt,.invalid reason ds)) →
    Client.Request x c action → Duty t a x c opt (.invalid reason ds)

structure Tasks (t : Tools) : Prop where
  build : Positive t .build
  run : Positive t .run
  vet : Positive t .vet
  rejectBuild : Negative t .build
  rejectRun : Negative t .run
  rejectVet : Negative t .vet

variable {t : Tools} {action : ThorShipPlan.Action}

theorem positives (ok : Settled t) (included : member action) : Positive t action :=
  fun a x c o b fair source req =>
    ok a x c o (.valid b) fair source ⟨req.1,req.2.1,rfl⟩ (req.2.2.symm ▸ included)

theorem negatives (ok : Settled t) (included : member action) : Negative t action :=
  fun a x c o first ds fair source req =>
    ok a x c o (.invalid first ds) fair source ⟨req.1,req.2.1,rfl⟩ (req.2.2.symm ▸ included)

theorem fromTasks (h : Tasks t) : Settled t := by
  intro a x c opt decision fair src req mode
  simp only [member,List.mem_cons,List.not_mem_nil,or_false] at mode
  cases decision with
  | valid b =>
    rcases mode with build | run | vet
    · exact h.build _ _ _ _ _ fair src ⟨req.1,req.2.1,build⟩
    · exact h.run _ _ _ _ _ fair src ⟨req.1,req.2.1,run⟩
    · exact h.vet _ _ _ _ _ fair src ⟨req.1,req.2.1,vet⟩
  | invalid first ds =>
    rcases mode with build | run | vet
    · exact h.rejectBuild _ _ _ _ _ _ fair src ⟨req.1,req.2.1,build⟩
    · exact h.rejectRun _ _ _ _ _ _ fair src ⟨req.1,req.2.1,run⟩
    · exact h.rejectVet _ _ _ _ _ _ fair src ⟨req.1,req.2.1,vet⟩

theorem exactTasks : Settled t ↔ Tasks t := by
  refine ⟨fun h => ⟨positives h ?_,positives h ?_,positives h ?_,
    negatives h ?_,negatives h ?_,negatives h ?_⟩, fromTasks⟩ <;> simp [member]

theorem rejoin {more : Flow.Source} :
    Correct (standard t.equipment more) t ↔
      (Tasks t ∧ Remaining t more) ∧ Rest (standard t.equipment more) t := by
  rw [decomposition,exactTasks]

end Production.Standard.Primary
