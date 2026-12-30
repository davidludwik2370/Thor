/- List checks with indices. A check cannot succeed on a common prefix
   when either side has more components. -/
namespace Practical.Cleanup
set_option autoImplicit false

variable {α : Type}

def zipCheck (f : Nat → α → α → Bool) : Nat → List α → List α → Bool
  | _, [], [] => true
  | i, a::as, b::bs => f i a b && zipCheck f (i+1) as bs
  | _, _, _ => false

theorem atLeft {f : Nat → α → α → Bool} {n xs ys}
    (ok : zipCheck f n xs ys) {i x} (mem : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ f (n+i) x y := by
  induction xs generalizing i ys n with
  | nil => simp at mem
  | cons a as ih =>
    cases ys with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
      cases i with
      | zero => simp at mem; subst x; exact ⟨b,rfl,p⟩
      | succ i =>
        obtain ⟨z,h,g⟩ := ih q (i := i) mem
        exact ⟨z,h,by rwa [show n+i.succ = n+1+i by omega]⟩

theorem atRight {f : Nat → α → α → Bool} {n xs ys}
    (ok : zipCheck f n xs ys) {i y} (mem : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f (n+i) x y := by
  induction ys generalizing i xs n with
  | nil => simp at mem
  | cons b bs ih =>
    cases xs with
    | nil => contradiction
    | cons a as =>
      have both : f n a b && zipCheck f (n+1) as bs := ok
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp both
      cases i with
      | zero => simp at mem; subst y; exact ⟨a,rfl,p⟩
      | succ i =>
        obtain ⟨x,h,g⟩ := ih q (i := i) mem
        exact ⟨x,h,by rwa [show n+i.succ = n+1+i by omega]⟩

end Practical.Cleanup
