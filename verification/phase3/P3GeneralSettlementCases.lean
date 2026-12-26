import P3GeneralRowPrefixes
import P3GeneralRowAllocated

namespace Production.Standard.General.Pure.Settlement.Tests
open PartC History
set_option autoImplicit false

variable {rs : Ref → Prop} {x : Ref} {r : Row} {w : Window} {tail : List Row}

-- No amount of reborrowing or moving between names can discharge
-- an allocation that is absent from the result.
theorem transferOnly (move : r.op = some (.transfer w)) :
    Fate rs x (r::tail) ↔ Fate rs x tail := by
  constructor
  · intro fate
    cases fate with
    | later _ yes => exact yes
    | freed op _ | moved _ op _ _ _ _ => simp [move] at op
  exact .later (by simp [affects,move])

theorem unrelated (release : r.op = some (.release w))
    (different : x ≠ Production.origin w.base) :
    Fate rs x (r::tail) ↔ Fate rs x tail := by
  constructor
  · intro fate
    cases fate with
    | later _ yes => exact yes
    | freed op same => rw [release] at op; cases op; contradiction
    | moved _ op _ _ _ _ => simp [release] at op
  exact .later (by simp [affects,release,different])

theorem differentGeneration (release : r.op = some (.release w))
    (different : x.generation ≠ w.base.generation) (notReturned : ¬rs x) :
    ¬Fate rs x [r] := by
  rw [unrelated release (show x ≠ Production.origin w.base from
    fun eq => different (by rw [eq]; rfl))]
  intro fate
  cases fate with | result paid => exact notReturned paid

theorem resizeAlone (move : r.op = some (.relocate w))
    (same : x = Production.origin w.base)
    (noNewOwner : ∀ z : Ref, z.generation = r.before.next → ¬rs z) :
    ¬Fate rs x [r] := by
  intro fate
  cases fate with
  | later miss _ => exact miss (by simp [affects,move,same])
  | freed op _ => simp [move] at op
  | moved fresh op _ new _ more =>
    cases more with
    | result delivered => exact noNewOwner (Production.origin fresh.base) new delivered

theorem actualTransfer (move : r.op = some (.transfer w)) :
    Fate rs (Production.origin w.base) [r] ↔ rs (Production.origin w.base) := by
  rw [transferOnly move]
  exact ⟨fun h => by cases h; assumption,Fate.result⟩

end Production.Standard.General.Pure.Settlement.Tests
