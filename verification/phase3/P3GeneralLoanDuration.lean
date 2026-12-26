import P3GeneralLoanEvents

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
open PartC Lifetime Agreement Contracts
set_option autoImplicit false

def unusedAfter (view : AccessPath) (xs : List Row) : Bool :=
  xs.all fun x => x.routes.all fun r => !via view.localSlot r

theorem unusedIff {view xs} : unusedAfter view xs ↔
    ∀ r ∈ xs, ∀ u ∈ r.routes, ¬u.descends view.localSlot := by
  simp [unusedAfter,← Bool.not_eq_true,viaIff]

-- Only future use matters. On the first conflicting operation
-- there must be no use at all in the suffix. Thus one pass suffices.
def duration (src view : AccessPath) (ex : Bool) : List Row → Bool
  | [] => true
  | r :: rs => if competing src view ex r then unusedAfter view rs else duration src view ex rs

theorem durationIff {src view ex xs} :
    duration src view ex xs ↔ loan view (Agreement.conflict src view ex) xs := by
  induction xs with
  | nil =>
    refine ⟨fun _ pre op rest eq => ?_,fun _ => rfl⟩
    simp at eq
  | cons r rs ih =>
    rw [duration]
    split
    · rename_i yes
      rw [unusedIff]
      constructor
      · intro clean pre op rest eq _ later mem
        apply clean later
        cases pre with
        | nil => exact (List.cons.inj eq).2.symm ▸ mem
        | cons a as =>
          rw [(List.cons.inj eq).2]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ mem)
      · intro ok
        exact ok [] r rs rfl (competingIff.mp yes)
    · rename_i no
      rw [ih]
      constructor
      · intro ok pre op rest eq cl
        cases pre with
        | nil => cases eq; exact False.elim (no (competingIff.mpr cl))
        | cons a as => exact ok as op rest (List.cons.inj eq).2 cl
      · intro ok pre op rest eq
        exact ok (r::pre) op rest (congrArg (r :: ·) eq)

theorem ownerConflict {src y : AccessPath} {r : Row} {w a}
    (touch : accessed r.op = some w) (aliasEq : sameAllocation w.base src.allocation.base)
    (mem : a ∈ r.routes) (region : a.allocation = w) (outside : ¬a.descends y.localSlot)
    {rest : List Row} {row : Row} {use : AccessPath} (later : row ∈ rest)
    (found : use ∈ row.routes) (uses : use.descends y.localSlot) :
    ¬loan y (Agreement.conflict src y true) (r :: rest) := by
  intro ok
  exact ok [] r rest rfl (Or.inr ⟨rfl,w,touch,aliasEq,a,mem,region,outside⟩) row later use found uses


end Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
