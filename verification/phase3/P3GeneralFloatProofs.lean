import P3GeneralHostScalar

namespace Production.Standard.General.Floating
set_option autoImplicit false

-- Characterize the nearest lattice point without referring to the
-- executable root selection. At a midpoint parity decides the result.
def NearestRoot (n d y : Nat) : Prop :=
  ∃ r : Nat, r*r*d ≤ n ∧ n < (r+1)*(r+1)*d ∧
    ((y = r ∧ 4*n ≤ d*(2*r+1)^2) ∨ (y = r+1 ∧ d*(2*r+1)^2 ≤ 4*n)) ∧
    (4*n = d*(2*r+1)^2 → y%2 = 0)

theorem nearestRoot (n d : Nat) (pos : 0 < d) : NearestRoot n d (rootSignificand n d) := by
  refine ⟨(n/d).sqrt,(Nat.le_div_iff_mul_le pos).mp (Nat.sqrt_le _),
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_sqrt _),?_⟩
  unfold rootSignificand
  dsimp only
  split <;> omega

theorem nearestRoot_unique {n d x y : Nat} (first : NearestRoot n d x)
    (second : NearestRoot n d y) : x = y := by
  obtain ⟨a,l,r,f,p⟩ := first
  obtain ⟨b,h,k,g,q⟩ := second
  have bound : a = b := by
    rcases Nat.lt_trichotomy a b with e|e|e
    · have := Nat.mul_le_mul_right d (Nat.mul_self_le_mul_self (show a+1 ≤ b by omega))
      omega
    · exact e
    · have := Nat.mul_le_mul_right d (Nat.mul_self_le_mul_self (show b+1 ≤ a by omega))
      omega
  subst b
  omega

theorem zeroRoot (x : Value) (h : x.magnitude = 0) : root x = some x := by
  simp [root,h]

theorem negativeRoot (x : Value) (h : x.magnitude ≠ 0) (s : x.negative = true) :
    root x = none := by simp [root,h,s,guard,failure]

theorem rootCertified {x v : Value} (h : x.magnitude ≠ 0) (got : root x = some v) :
    x.negative = false ∧ v.width = x.width ∧
    v.magnitude = rootMagnitude x.magnitude x.width ∧
    round v.decimal.value x.width = some v.magnitude := by
  simp only [root, h, beq_iff_eq, ↓reduceIte] at got
  obtain ⟨_,s,left⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨y,build,right⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨_,locked,done⟩ := Option.bind_eq_some_iff.mp right
  cases done
  have width : v.width = x.width := by
    unfold make at build
    obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp build
    split at r
    · cases r
      rfl
    · contradiction
  simp [guard,failure] at s locked
  exact ⟨s,width,locked,width ▸ stable v⟩

end Production.Standard.General.Floating

namespace Production.Standard.General.Resolved.Core.Early
open PartC
set_option autoImplicit false

theorem restoredFloat {w raw item} (ok : floatRecover w raw = some item) :
    ∃ v, item = Item.floating v ∧ floatImage v = raw ∧ v.width = w ∧
      raw.references = [] ∧ Floating.round v.decimal.value w = some v.magnitude := by
  unfold floatRecover at ok
  obtain ⟨_,refs,r⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨v,build,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,exactImage,done⟩ := Option.bind_eq_some_iff.mp r
  cases done
  have width : v.width = w := by
    unfold Floating.make at build
    obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp build
    split at r
    · cases r
      rfl
    · contradiction
  simp [guard,failure] at refs exactImage
  exact ⟨v,rfl,exactImage,width,refs.2,width ▸ Floating.stable v⟩

end Production.Standard.General.Resolved.Core.Early
