import P3VetEvidence
import P3Reviewed
import P3VetDelivery

namespace Production.Standard.VetDelivery
open PartC Native Vetting
open Flow (runtime)
set_option autoImplicit false

-- A successful report has obligations over every prefix. A failure
-- needs just one feasible startup, path and final attempted operation.
-- An incomplete search is deliberately not evidence in either direction.
def ByPaths (d : Flow.Machine) (r : Report) (n : Int) : Prop :=
  match r.verdict with
  | .safe => n = 0 ∧ Flow.Path.Started d ∧ (∀ w, Flow.Path.clear d w) ∧
      Replay.ready r.analysis ∧
      (Replay.run r.analysis = some .exhausted ∨ Replay.run r.analysis = some .invariant)
  | .unsafeCode => n = 3 ∧ (∃ w, Flow.Path.witness d w r.trace) ∧ Replay.ready r.analysis ∧
      Replay.run r.analysis = some (.witnessed r.trace)
  | .undetermined => n = 0 ∧ r.gaps > 0 ∧ r.trace = [] ∧
      (Replay.ready r.analysis = false ∨ Replay.run r.analysis = some .unresolved)

theorem unchanged {d r n} :
    Verdict (Flow.memory d) r n ↔ ByPaths d r n := by
  unfold Verdict ByPaths
  cases r.verdict <;> simp only [Flow.Path.safe,Flow.Path.failure,and_assoc]

-- Include the other source route, which has a literal, empty main.
-- Dispatch depends on the original request and never on the report.
def ForSource (env : Scope.Equipment) (p : Platform) (x : Input)
    (b : Behavior) (r : Report) (n : Int) :=
  (∃ i f, Reference.Applies env p x i f ∧ b = Reference.scalar f ∧
    Verdict b.memory r n ∧ r.verdict ≠ .unsafeCode) ∨
  ((∀ i f, ¬ Reference.Applies env p x i f) ∧
    ∃ rt es, b = runtime rt es ∧ ByPaths rt.machine r n)

theorem selected {env more p x opt b r n}
    (good : Reviewed.standard env more p x = some (opt,.valid b)) :
    Verdict b.memory r n ↔ ForSource env p x b r n := by
  constructor
  · intro h
    by_cases used : ∃ i f, Reference.Applies env p x i f
    · obtain ⟨i,f,applies⟩ := used
      rw [Reviewed.scalar applies] at good
      cases good
      refine .inl ⟨_,_,applies,rfl,h,fun bad => ?_⟩
      rw [Verdict,bad] at h
      exact incompatible Reference.noAccess h.2.1
    · have skip := fun i f (a : Reference.Applies env p x i f) => used ⟨i,f,a⟩
      rw [Reviewed.standard,Reference.elsewhere skip] at good
      obtain ⟨_,rt,es,_,_,rfl⟩ := Flow.defined good
      exact .inr ⟨skip,rt,es,rfl,unchanged.mp h⟩
  · rintro (⟨_,_,_,_,h,_⟩ | ⟨_,rt,es,rfl,h⟩)
    · exact h
    · exact unchanged.mpr h

theorem reported {t : Tools} {more a x opts b c result log n}
    (proof : Correct (Reviewed.standard t.equipment more) t) (fair : Schedule.Fair a.choices)
    (valid : Reviewed.standard t.equipment more a.platform x = some (opts,.valid b))
    (cmd : Client.Request x c .vet) (actual : Client.Exit t.processor a x result log n) :
    ∃ r, log.reports = [r] ∧ Findings c r ∧ ForSource t.equipment a.platform x b r n := by
  obtain ⟨r,shown,h,ok,_⟩ := observed proof fair valid cmd actual
  exact ⟨r,shown,h,(selected valid).mp ok⟩

end Production.Standard.VetDelivery
