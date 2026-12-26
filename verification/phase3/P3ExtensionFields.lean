import P3Extension
import P3HostTrace

namespace Production.Standard.Extension
open PartC Reviewed Reviewed.Coverage
open Primary (member Duty On At Rest factor)
set_option autoImplicit false

-- Positive and negative obligations keep the same quantifiers as the
-- original six. The added reader is fixed before any proofs are given.
def Positive (read : Reader) (t : Tools) (action : ThorShipPlan.Action) :=
  ∀ a x c opt b, Schedule.Fair a.choices →
    (∀ more, standard t.equipment (applyTo read more) a.platform x = some (opt,.valid b)) →
    Client.Request x c action → Duty t a x c opt (.valid b)

def Negative (read : Reader) (t : Tools) (action : ThorShipPlan.Action) :=
  ∀ a x c opt first ds, Schedule.Fair a.choices →
    (∀ more, standard t.equipment (applyTo read more) a.platform x = some (opt,.invalid first ds)) →
    Client.Request x c action → Duty t a x c opt (.invalid first ds)

structure Tasks (read : Reader) (t : Tools) : Prop where
  build : Positive read t .build
  run : Positive read t .run
  vet : Positive read t .vet
  rejectBuild : Negative read t .build
  rejectRun : Negative read t .run
  rejectVet : Negative read t .vet

def Settled (read : Reader) (t : Tools) :=
  ∀ a x c opt d, Schedule.Fair a.choices →
    (∀ more, standard t.equipment (applyTo read more) a.platform x = some (opt,d)) →
    Client.Request x c c.action → member c.action → Duty t a x c opt d

def Remaining (read : Reader) (t : Tools) (more : Flow.Source) :=
  On (standard t.equipment (applyTo read more)) t (fun p x _ => ¬FixedBy read t.equipment p x)

variable {t : Tools} {read later : Reader} {more : Flow.Source}
  {action : ThorShipPlan.Action} {a : Attempt} {x : Input} {c : Argv.Command}

theorem fromTasks (h : Tasks read t) : Settled read t := by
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

theorem positive (ok : Settled read t) (included : member action) : Positive read t action :=
  fun a x c o b fair source req =>
    ok a x c o (.valid b) fair source ⟨req.1,req.2.1,rfl⟩ (req.2.2.symm ▸ included)

theorem negative (ok : Settled read t) (included : member action) : Negative read t action :=
  fun a x c o first ds fair source req =>
    ok a x c o (.invalid first ds) fair source ⟨req.1,req.2.1,rfl⟩ (req.2.2.symm ▸ included)

theorem exactTasks : Settled read t ↔ Tasks read t := by
  refine ⟨fun h => ⟨positive h ?_,positive h ?_,positive h ?_,
    negative h ?_,negative h ?_,negative h ?_⟩, fromTasks⟩ <;> simp [member]

theorem original (all : Settled read t) : Primary.Settled t := by
  intro a x c o d fair src
  exact all a x c o d fair (fun _ => src _)

theorem previous (all : Settled (next read later) t) : Settled read t := by
  intro a x c o d fair src
  apply all _ _ _ _ _ fair
  intro extra
  rw [compose]
  exact src _

theorem fixedAt (total : Settled read t) (fixed : FixedBy read t.equipment a.platform x) :
    At (standard t.equipment (applyTo read more)) t a x c := by
  intro o d fair good req sel
  exact total _ _ _ _ _ fair (fun other => (fixed other more).trans good) req sel

theorem rejoin :
    Correct (standard t.equipment (applyTo read more)) t ↔
      (Tasks read t ∧ Remaining read t more) ∧ Rest (standard t.equipment (applyTo read more)) t := by
  rw [factor,← exactTasks]
  apply and_congr_left
  intro _
  constructor
  · intro h
    exact ⟨fun u y cmd o d fair src req sel =>
      h u y cmd o d fair (src more) req sel trivial,
      fun u y cmd o d fair src req sel _ => h u y cmd o d fair src req sel trivial⟩
  · rintro ⟨core,rest⟩ u y cmd o d fair src req sel _
    by_cases known : FixedBy read t.equipment u.platform y
    · exact fixedAt (more := more) core known o d fair src req sel
    · exact rest u y cmd o d fair src req sel known

theorem unmonitored {s : Provision.System} (proof : Tasks read s.tools) : Settled read s.direct := by
  intro a x cmd opt d fair known req mode
  exact Provision.eraseDuty (s := s) (fromTasks proof a x cmd opt d fair known req mode)

end Production.Standard.Extension
