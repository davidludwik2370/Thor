import P3GeneralSpecOperators

namespace Practical.Expr
open Production.Standard Production.Standard.General.Spec
set_option autoImplicit false

abbrev Bytes := List UInt8
def copies (s : Bytes) (n : Nat) := (List.replicate n s).flatten

-- Each iteration handles the low bit. The remaining count is the
-- original count shifted by the number of iterations already emitted.
-- After the last nonzero chunk, later slots are empty even for 128 bits.
def emit : Nat → Nat → Bytes → Bytes → Bytes
  | 0, _, _, acc => acc
  | slots+1, n, chunk, acc =>
    emit slots (n/2) (if n/2 = 0 then [] else chunk ++ chunk)
      (if n.testBit 0 then acc ++ chunk else acc)

theorem twice (s : Bytes) (m : Nat) :
    copies (s ++ s) m = copies s (2*m) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    simp [copies,List.replicate_succ] at ih ⊢
    exact ih

theorem emitted (slots n : Nat) (s acc : Bytes) (fits : n < 2^slots) :
    emit slots n s acc = acc ++ copies s n := by
  induction slots generalizing n s acc with
  | zero =>
    have eq : n = 0 := by simpa using fits
    simp [eq,emit,copies]
  | succ bits ih =>
    rw [Nat.pow_succ] at fits
    rw [emit,ih _ _ _ (by omega)]
    have more : copies (if n/2 = 0 then [] else s ++ s) (n/2) = copies s (2*(n/2)) := by
      rw [← twice]
      split
      · rename_i last; simp [last,copies]
      · rfl
    rw [more,Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    split
    · conv => rhs; arg 2; arg 2; rw [show n = 2*(n/2)+1 by omega]
      simp [copies,List.replicate_succ]
    · rw [show 2*(n/2) = n by omega]

theorem length (s : Bytes) (n : Nat) :
    (copies s n).length = s.length*n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [copies,List.replicate_succ,Nat.mul_succ,Nat.add_comm] at ih ⊢; omega

theorem result {n s count k out}
    (legal : Operators.repetition n s count k = some out) :
    0 ≤ k ∧ s.bytes.length*k.toNat ≤ Constants.limit ∧
    out.ty = s.ty ∧ out.bytes = copies s.bytes k.toNat := by
  simp only [Operators.repetition,Bind.bind,Option.bind_eq_some_iff] at legal
  obtain ⟨_,_,_,_,v,repeatOk,head⟩ := legal
  cases head
  have size : Constants.repeatable ⟨s.bytes.map UInt8.toNat,none⟩ k := by
    cases bad : Constants.repeatable ⟨s.bytes.map UInt8.toNat,none⟩ k with
    | true => rfl
    | false => simp [Constants.times,bad,guard,failure] at repeatOk
  simp [Constants.times,size,guard] at repeatOk
  simp [Constants.repeatable,ThorValues.allowed] at size
  refine ⟨size.1,size.2,rfl,?_⟩
  split at repeatOk <;> cases repeatOk <;> simp_all [copies,List.map_flatten,Function.comp_def]

theorem delivery {n s count k out}
    (legal : Operators.repetition n s count k = some out)
    (slots : Nat) (fits : k.toNat < 2^slots) :
    emit slots k.toNat s.bytes [] = out.bytes ∧ out.ty = s.ty ∧
    out.bytes.length = s.bytes.length*k.toNat ∧ out.bytes.length ≤ Constants.limit := by
  obtain ⟨_,limit,ty,bytes⟩ := result legal
  simp [emitted _ _ _ _ fits,ty,bytes,length,limit]

end Practical.Expr
