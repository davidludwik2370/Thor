import P3CallSteps

namespace Production.Standard.Calls
set_option autoImplicit false

-- The size argument on repeated squaring counts bits. This covers
-- zero, overflow modulo 2^w and every representable exponent.
theorem Arithmetic.digits_correct {w : Nat} (x : BitVec w)
    (k n : Nat) (bound : n < 2 ^ k) : digits x k n = x ^ n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at bound
    have : n = 0 := by omega
    subst n
    simp [digits]
  | succ k ih =>
    rw [digits]
    split
    · rename_i h
      have : n = 0 := eq_of_beq h
      simp [this]
    · rw [Nat.pow_succ] at bound
      have small : n/2 < 2^k := by omega
      rw [ih _ small]
      dsimp only
      split
      · rename_i h
        have : n % 2 = 0 := eq_of_beq h
        rw [← BitVec.pow_add]
        congr 1
        omega
      · rename_i h
        have : n % 2 ≠ 0 := by simpa using h
        rw [← BitVec.pow_add, ← BitVec.pow_succ]
        congr 1
        omega

theorem Arithmetic.power_correct {w : Nat} (x y : BitVec w) :
    signedPower x y = if y.msb then none else some (x ^ y.toNat) := by
  rw [signedPower, digits_correct x w y.toNat y.isLt]

theorem found_iff (needle : Datum) (tail : List Datum) :
    reduceValues .contains (needle::tail) = some (.flag true) ↔ needle ∈ tail := by
  simp [reduceValues]

open PartC
variable (s : State) (code : List Step) (deferred : List (Site × Site))
  (outer : List Scope) (fs : Package) (vs : List Datum)

-- Even the tail after an early match must have been evaluated. The
-- reducer consumes the entire argument list and nothing below it.
theorem search_stack (x : Datum) (ys : List Datum)
    (stack : s.frame.stack = (x :: ys).reverse ++ vs) :
    advance s (.reduce .contains (x :: ys).length []) code deferred outer fs =
      some (.advance none none
        ⟨{s.frame with scopes := ⟨code,deferred⟩ :: outer, stack := .flag (ys.contains x) :: vs},s.saved⟩) := by
  have take : (s.frame.stack.take (x::ys).length).reverse = (x::ys) := by
    rw [stack, ← List.length_reverse (as := x::ys),List.take_left,List.reverse_reverse]
  have drop : s.frame.stack.drop (x::ys).length = vs := by
    rw [stack, ← List.length_reverse (as := x::ys),List.drop_left]
  have fits : (x::ys).length ≤ s.frame.stack.length := by simp [stack]
  simp only [advance,take,drop,fits]
  rfl

theorem negative_exponent (p : Site) (x n : BitVec 64) (negative : n.msb = true)
    (stack : s.frame.stack = .number n :: .number x :: vs) :
    advance s (.arithmetic p .power none none) code deferred outer fs =
      some (.stop (.trapped p "negative integer exponent")) := by
  simp only [advance,stack,calculate,Arithmetic.word,Arithmetic.signedPower,negative]
  rfl

end Production.Standard.Calls
