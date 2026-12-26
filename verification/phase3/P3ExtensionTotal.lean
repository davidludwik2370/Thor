import P3ActiveSource

namespace Production.Standard.Extension
open PartC Reviewed
set_option autoImplicit false

def Independent (read : Reader) (env : Scope.Equipment) :=
  ∀ a b, standard env (applyTo read a) = standard env (applyTo read b)

variable {env : Scope.Equipment} {p : Platform} {x : Input} {i : Origins.Prepared}
variable {read later : Reader}

theorem complete :
    Independent read env ↔ ∀ p x i, Scope.Entry env p x i →
      ∀ n, classify read (Physical.effective x) p (canonical i) n ≠ some .pending := by
  constructor
  · intro h p x i entry n gap
    have fixed : FixedBy read env p x := fun a b => by rw [h a b]
    exact (pending entry).mpr ⟨n,gap⟩ fixed
  · intro cover a b
    funext p x
    by_cases h : ∃ i, Scope.Entry env p x i
    · obtain ⟨i,e⟩ := h
      have fixed : FixedBy read env p x := by
        apply Classical.byContradiction
        intro need
        obtain ⟨n,answer⟩ := (pending e).mp need
        exact cover p x i e n answer
      exact fixed a b
    have absent (more : Flow.Source) : standard env more p x = none := by
      cases hit : standard env more p x with
      | none => rfl
      | some ans =>
        obtain ⟨i,e,_⟩ := (domain (env := env) (more := more) (p := p) (x := x)).mp
          (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
        exact (h ⟨_,e⟩).elim
    rw [absent,absent]

-- Any eventual elimination of source gaps removes the extra command
-- obligation. The separate duties for generation and edits remain.
theorem sourceClosed {t : Tools} (bound : Independent read t.equipment) (more : Flow.Source) :
    Correct (standard t.equipment (applyTo read more)) t ↔
      Tasks read t ∧ Primary.Rest (standard t.equipment (applyTo read more)) t := by
  rw [rejoin]
  have covered : Remaining read t more := by
    intro a x c o d _ _ _ _ gap
    exact False.elim (gap (fun l r => by rw [bound l r]))
  simp only [covered,and_true]

-- Positive progress requires both an old gap and a new response.
-- Adding any later reader cannot change an answer already determined.
theorem preserves (fixed : FixedBy read env p x) (a b : Flow.Source) :
    standard env (applyTo (next read later) a) p x = standard env (applyTo read b) p x := by
  rw [compose]
  exact fixed _ _

theorem progress (entry : Scope.Entry env p x i) (old : ¬FixedBy read env p x) :
    FixedBy (next read later) env p x ↔ (later p (canonical i)).isSome := by
  obtain ⟨gap,noneYet⟩ := (missingBy entry).mp old
  cases h : later p (canonical i) with
  | none =>
    have still : ¬FixedBy (next read later) env p x :=
      (missingBy entry).mpr ⟨gap,by simp [next,noneYet,h]⟩
    simp [still]
  | some plan =>
    have ready : FixedBy (next read later) env p x := by
      apply Classical.byContradiction
      intro miss
      have absent := ((missingBy entry).mp miss).2
      simp [next,noneYet,h] at absent
    simp [ready]

open RequestTests (host)
open Reviewed.Tests (ask)

theorem missingFloat : ¬ Independent active Coverage.Tests.installed := by
  intro independent
  apply stillOpen (env := Coverage.Tests.installed) (a := .vet) (by simp) trivial
  intro a b
  rw [independent a b]

-- A conflict is detectable even without evaluating the programs.
theorem orderMatters (why : Cause) :
    let l : Reader := fun _ _ => some (.reject why [])
    let r : Reader := fun _ _ => some (.reject why [why])
    next l r ≠ next r l := by
  intro l r h
  have impossible := congrFun (congrFun h host) (Reviewed.Tests.prepared "" .build)
  change some (Flow.Plan.reject why []) = some (Flow.Plan.reject why [why]) at impossible
  cases impossible

end Production.Standard.Extension
