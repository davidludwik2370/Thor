import VtStartup
import VtAlternative

namespace Practical.Verdicts.Decision
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Native Vetting.Replay

-- Interpretation is supplied by the source side, before analysis.
-- This index prevents transporting evidence to a different program.
abbrev Meaning := Startup.Project → Machine
structure Review (meaning : Meaning) where
  project : Startup.Project
  audit : Startup.Audit
  execution : Alternative.Review (meaning project)

variable {meaning : Meaning} (r : Review meaning)
def model := meaning r.project
def context := Startup.cmd r.project
def first := Startup.early r.project r.audit
def ready := Startup.ready r.project r.audit
def result := (Alternative.output r.execution).answer
def tree : Finish → VetVerdict.Search
  | .exhausted => .finished
  | .witnessed _ => .candidate true
  | _ => .gap
def verdict := label (VetVerdict.decideProject (ready r)
  (result r).witness (result r == .exhausted) (result r == .invariant))
def shownTrace := if ready r then (result r).trace else []
def code : Verdict → Int
  | .unsafeCode => 3
  | _ => 0

theorem safe :
    verdict r = .safe ↔ ready r ∧
      ((result r) = .exhausted ∨ (result r) = .invariant) := by
  unfold verdict
  cases ready r <;> cases result r <;> simp [label,VetVerdict.decideProject,Finish.witness,beq_iff_eq]

theorem failure :
    verdict r = .unsafeCode ↔ ready r ∧ result r = .witnessed (shownTrace r) := by
  unfold verdict shownTrace
  cases ready r <;> cases result r <;> simp [label,VetVerdict.decideProject,
    Finish.trace,Finish.witness]

theorem pending :
    verdict r = .undetermined ↔ ready r = false ∨ result r = .unresolved := by
  unfold verdict
  cases ready r <;> cases result r <;> simp [label,VetVerdict.decideProject,Finish.witness]

theorem validated (ok : verdict r ≠ .undetermined) : ready r := by
  cases h : ready r with
  | false => exact (ok ((pending r).mpr (.inl h))).elim
  | true => rfl

theorem traceFree (ok : verdict r ≠ .unsafeCode) : shownTrace r = [] := by
  unfold shownTrace
  split
  · rename_i good
    cases eq : result r with
    | witnessed tr =>
      apply False.elim
      apply ok
      exact (failure r).mpr ⟨good,by simp [shownTrace,good,eq,Finish.trace]⟩
    | _ => rfl
  · rfl

-- Supply the three implications required by the existing model. No
-- assumption of project safety or of compiler correctness occurs here.
def evidence {report : Report} (same : report.trace = shownTrace r) :
    Evidence (memory (model r)) report where
  startup := ready r
  search := tree (result r)
  fallback := result r == .invariant
  closed _ h := by
    cases eq : result r <;> rw [eq] at h
    · exact (Alternative.exhausted eq).2
    all_goals cases h
  alternative _ h := (Alternative.independent (beq_iff_eq.mp h)).2.2.2
  witnessed start h := by
    cases eq : result r <;> rw [eq] at h
    all_goals first | cases h; done | skip
    rw [same,shownTrace,ite_eq_left start,eq]
    exact (Alternative.violation eq).1

theorem agrees {report : Report} (v : report.verdict = verdict r)
    (t : report.trace = shownTrace r) : matchesReport (evidence r t) := by
  rw [matchesReport,v,verdict]
  simp only [evidence]
  cases result r <;> rfl

theorem unsafeWitness (found : verdict r = .unsafeCode) :
    ∃ w, Path.witness (model r) w (shownTrace r) :=
  (Alternative.violation ((failure r).mp found).2).2

theorem allEntries (yes : verdict r = .safe) :
    Safe (memory (model r)) := by
  rcases ((safe r).mp yes).2 with path|other
  · exact (Alternative.exhausted path).2
  · exact (Alternative.independent other).2.2.2

theorem noIncomplete (unfinished : (Search.result r.execution.primary).answer = .unresolved)
    (other : Alternative.check r.execution.other = false) :
    verdict r = .undetermined :=
  (pending r).mpr (.inr (Alternative.gap.mpr ⟨unfinished,other⟩))

end Practical.Verdicts.Decision
