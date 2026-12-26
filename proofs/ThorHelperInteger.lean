import ThorDigits
import ThorValues

/- Exact backend operations are the leaves. The loop, sign adjustment,
   invalid operands and operator selection are resolved by Thor. -/
namespace ThorHelperInteger

def power (acc base : Int) (n : Nat) : Int :=
  if n = 0 then acc
  else power (if n%2 = 1 then acc * base else acc) (base*base) (n/2)
termination_by n
decreasing_by omega

theorem square (acc base : Int) (n : Nat) : power acc base n = acc * base^n := by
  induction n using Nat.strongRecOn generalizing acc base with
  | ind n ih =>
    rw [power]
    split
    · subst n; simp
    · rw [ih (n/2) (by omega),show base*base = base^2 by simp [Int.pow_succ],← Int.pow_mul]
      split
      · rw [Int.mul_assoc,Int.mul_comm base,← Int.pow_succ]; congr 2; omega
      · congr 2; omega

def adjust (rem divisor : Int) :=
  if rem ≠ 0 ∧ rem.sign ≠ divisor.sign then rem + divisor else rem

theorem modulo (a b : Int) (nz : b ≠ 0) :
    adjust (a.tmod b) b = a.fmod b := by
  rw [Int.fmod_eq_tmod]
  by_cases h : b ∣ a
  · simp [adjust,h,Int.tmod_eq_zero_of_dvd h]
  · have ne := mt Int.dvd_of_tmod_eq_zero h
    have na : a ≠ 0 := by intro e; simp [e] at h
    simp only [adjust,ne,Int.sign_tmod,h,↓reduceIte,ne_eq,not_false_eq_true,true_and]
    by_cases x : 0 ≤ a <;> by_cases y : 0 ≤ b
    · simp [x,y,Int.sign_eq_one_of_pos (show 0 < a by omega),Int.sign_eq_one_of_pos (show 0 < b by omega)]
    · simp [x,y,Int.sign_eq_one_of_pos (show 0 < a by omega),Int.sign_eq_neg_one_of_neg (show b < 0 by omega)]
    · simp [x,y,Int.sign_eq_neg_one_of_neg (show a < 0 by omega),Int.sign_eq_one_of_pos (show 0 < b by omega)]
      omega
    · simp [x,y,Int.sign_eq_neg_one_of_neg (show a < 0 by omega),Int.sign_eq_neg_one_of_neg (show b < 0 by omega)]
      omega

def shift (a : Int) (k : Nat) :=
  let d : Int := ↑(2^k : Nat)
  a.tdiv d - if a < 0 ∧ a.tmod d ≠ 0 then 1 else 0

theorem arithmetic (a : Int) (k) : shift a k = a >>> k := by
  have h : (0:Int) < ↑(2^k : Nat) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2) (n:=k)
  rw [Int.shiftRight_eq_div_pow]
  simp only [shift,Int.tdiv_eq_ediv,Int.sign_eq_one_of_pos h,Int.dvd_iff_tmod_eq_zero]
  split <;> split <;> omega

inductive Op where | add | sub | mul | div | rem | mod | pow | shl | shr deriving DecidableEq
inductive Fault where | zero | exponent | negativeShift deriving DecidableEq

def value (op : Op) (a b : Int) : Except Fault Int :=
  match op with
  | .add => .ok (a+b)
  | .sub => .ok (a-b)
  | .mul => .ok (a*b)
  | .div => if b = 0 then .error .zero else .ok (a.tdiv b)
  | .rem => if b = 0 then .error .zero else .ok (a.tmod b)
  | .mod => if b = 0 then .error .zero else .ok (a.fmod b)
  | .pow => if b < 0 then .error .exponent else .ok (a^b.toNat)
  | .shl => if b < 0 then .error .negativeShift else .ok (a <<< b.toNat)
  | .shr => if b < 0 then .error .negativeShift else .ok (a >>> b.toNat)

def binary (op : Op) (a b : Int) : Except Fault Int :=
  match op with
  | .div | .rem | .mod =>
    if b = 0 then .error .zero else
    let q := a.tdiv b
    let r := a - b*q
    .ok (if op == .div then q else if op == .mod then adjust r b else r)
  | .pow => if b < 0 then .error .exponent else .ok (power 1 a b.toNat)
  | .shl | .shr => if b < 0 then .error .negativeShift else
    .ok (if op == .shl then a * 2^b.toNat else shift a b.toNat)
  | .add => .ok (a+b)
  | .sub => .ok (a-b)
  | .mul => .ok (a*b)

theorem exact (op a b) : binary op a b = value op a b := by
  cases op <;> simp [binary,value,arithmetic,Int.shiftLeft_eq,square,← Int.tmod_def]
  split <;> simp_all [modulo]


-- Infinite sign extension. Observe any finite prefix without imposing
-- a single limb width on signed arbitrary-precision values.
inductive Logic where | and | or | xor | clear deriving DecidableEq

def bit : Int → Nat → Bool
  | .ofNat x,i => x.testBit i
  | .negSucc x,i => !(x.testBit i)

theorem complement (x i) : bit (-x-1) i = !(bit x i) := by
  cases x with
  | ofNat a => change bit (-(a:Int)-1) i = _; rw [show -(a:Int)-1 = Int.negSucc a by omega]; rfl
  | negSucc a => rw [show -(Int.negSucc a)-1 = (a:Int) by omega]; simp [bit]

def window (n : Nat) : Int → Nat
  | .ofNat x => x
  | .negSucc x => x ^^^ (2^n-1)

theorem atBit {n i} (h : i < n) (x : Int) :
    (window n x).testBit i = bit x i := by
  cases x <;> simp [window,bit,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,h]

def logical (op : Logic) (n : Nat) (x y : Int) :=
  match op with
  | .and => window n x &&& window n y
  | .or => window n x ||| window n y
  | .xor => window n x ^^^ window n y
  | .clear => window n x &&& window n (-y-1)

def truth (op : Logic) (a b : Bool) :=
  match op with
  | .and => a && b
  | .or => a || b
  | .xor => a ^^ b
  | .clear => a && !b

theorem bitwise (op x y) {n i} (h : i < n) :
    (logical op n x y).testBit i = truth op (bit x i) (bit y i) := by
  cases op <;> simp [logical,truth,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,atBit h,complement]

end ThorHelperInteger
