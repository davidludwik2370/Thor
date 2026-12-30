import MsMirror

namespace Practical.Memory.Fault
open PartC Production Production.Standard Flow Vetting
open Practical.Cleanup Program Practical.Memory.Mirror
set_option autoImplicit false

-- Require a concrete attempted action. No assumption about the legality
-- of the final attempt and no execution of an invalid native program.
inductive First (fault : Mirror.Result) : Fragment.Point → Prop where
  | here {q e} : Tried machine q e → ¬passes q.1 e.access →
      failed e.access = fault → First fault q
  | after {q e} : Tried machine q e → passes q.1 e.access →
      First fault e.after → First fault q

theorem reached {fuel q val result}
    (kind : result = .readFault ∨ result = .releaseFault)
    (report : measure fuel q val = result) : First result q := by
  induction fuel generalizing q val with
  | zero => rcases kind with rfl|rfl <;> contradiction
  | succ n ih =>
    simp only [Mirror.measure] at report
    split at report
    · rcases kind with rfl|rfl <;> contradiction
    split at report
    · split at report
      · split at report <;> rcases kind with rfl|rfl <;> contradiction
      · rcases kind with rfl|rfl <;> contradiction
    · rcases kind with rfl|rfl <;> contradiction
    · rename_i e step
      have tried : Tried machine q e := ⟨0,step⟩
      split at report
      · rename_i bad
        exact .here tried (by simpa using bad) report
      · rename_i perm
        split at report
        · exact .after tried (by simpa using perm) (ih report)
        · rcases kind with rfl|rfl <;> contradiction

theorem impossible {fuel q val result}
    (kind : result = .readFault ∨ result = .releaseFault)
    (report : measure fuel q val = result) :
    ¬Practical.Verdicts.Reach.entire machine q := by
  have hit := reached kind report
  clear report
  induction hit with
  | here event no _ => exact fun all => no (Practical.Verdicts.Reach.access all event).1
  | after event _ _ ih => exact fun all => ih (Practical.Verdicts.Reach.access all event).2

end Practical.Memory.Fault
