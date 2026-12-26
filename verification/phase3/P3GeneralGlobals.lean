import P3GeneralHeaders

namespace Production.Standard.General.Reference.Surface
open PartC
set_option autoImplicit false

theorem pendingPositive (r : Row) (rs : List Row) : 0 < pendingCost (r::rs) := by
  simp only [pendingCost,StaticGroup.budget,List.map_cons,List.sum_cons]
  unfold StaticGroup.cost
  split <;> omega

-- Each binder and each group opening contributes one unit. More
-- passes cannot change either a success or an unresolved set of names.
theorem enoughPasses (c : Globals) (rows : List Row) (n m : Nat)
    (a : pendingCost rows ≤ n) (b : pendingCost rows ≤ m) :
    resolveTypes n c rows = resolveTypes m c rows := by
  induction n generalizing c rows m with
  | zero =>
    cases rows with
    | nil => cases m <;> rfl
    | cons r rs => exact False.elim (Nat.not_lt_of_le a (pendingPositive r rs))
  | succ n ih =>
    cases rows with
    | nil => cases m <;> rfl
    | cons r rs =>
      cases m with
      | zero => exact False.elim (Nat.not_lt_of_le b (pendingPositive r rs))
      | succ m =>
        simp only [resolveTypes]
        obtain ⟨d,ys⟩ := pass c (r::rs)
        by_cases small : pendingCost ys.reverse < pendingCost (r::rs)
        · simp only [small,ite_true]
          exact ih d ys.reverse m (by omega)
            (by omega)
        · simp only [small,ite_false]

end Production.Standard.General.Reference.Surface
