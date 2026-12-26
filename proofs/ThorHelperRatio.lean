import ThorHelperInteger

/- Rational zero observes 0/1 even when the runtime uses an empty header.
   Keep signs exact. No conversion through floating point is used. -/
namespace ThorHelperRatio
open ThorHelperInteger (Fault power square)

def plus (x y : Rat) :=
  Rat.normalize (x.num*y.den+y.num*x.den) (x.den*y.den) (Nat.mul_ne_zero x.den_nz y.den_nz)

def minus (x y : Rat) :=
  Rat.normalize (x.num*y.den-y.num*x.den) (x.den*y.den) (Nat.mul_ne_zero x.den_nz y.den_nz)

def times (x y : Rat) :=
  Rat.normalize (x.num*y.num) (x.den*y.den) (Nat.mul_ne_zero x.den_nz y.den_nz)

def quotient (x y : Rat) := Rat.divInt (x.num*y.den) (x.den*y.num)

theorem divide (x y) : quotient x y = x / y := by
  rw [Rat.div_def,Rat.inv_def]
  conv => rhs; lhs; rw [← Rat.num_divInt_den x]
  rw [Rat.divInt_mul_divInt]
  rfl

theorem compare (x y : Rat) :
    x.num * y.den < y.num * x.den ↔ x < y := (Rat.lt_iff x y).symm

def powered (x : Rat) (e : Int) :=
  let a := power 1 x.num e.natAbs
  let b := power 1 x.den e.natAbs
  if e < 0 then Rat.divInt b a else Rat.divInt a b

theorem exponent (x e) :
    powered x e = if e < 0 then (x ^ e.natAbs)⁻¹ else x ^ e.natAbs := by
  simp only [powered,square,Int.one_mul]
  split
  · rw [Rat.inv_def,Rat.pow_def]; simp
  · conv => rhs; rw [← Rat.num_divInt_den (x ^ e.natAbs)]
    rw [Rat.pow_def]; simp

def trunc (q : Rat) : Int := q.num.tdiv q.den

def rem (x y : Rat) := x - (trunc (x/y) : Rat) * y

def mod (x y : Rat) :=
  let r := rem x y
  if r ≠ 0 ∧ ((r < 0) ≠ (y < 0)) then r+y else r

inductive Op where | add | sub | mul | div | rem | mod | pow deriving DecidableEq

def value (op : Op) (a b : Rat) : Except Fault Rat :=
  match op with
  | .add => .ok (a+b)
  | .sub => .ok (a-b)
  | .mul => .ok (a*b)
  | .div => if b = 0 then .error .zero else .ok (a/b)
  | .rem => if b = 0 then .error .zero else .ok (rem a b)
  | .mod => if b = 0 then .error .zero else .ok (mod a b)
  | .pow =>
    if b.den ≠ 1 then .error .exponent
    else if a = 0 ∧ b < 0 then .error .zero
    else .ok (if b < 0 then (a ^ b.num.natAbs)⁻¹ else a ^ b.num.natAbs)

def binary (op : Op) (a b : Rat) : Except Fault Rat :=
  match op with
  | .add => .ok (plus a b)
  | .sub => .ok (minus a b)
  | .mul => .ok (times a b)
  | .div => if b.num = 0 then .error .zero else .ok (quotient a b)
  | .rem | .mod =>
    if b.num = 0 then .error .zero else
    let q := quotient a b
    let r := minus a (times (trunc q) b)
    if op == .mod ∧ r.num ≠ 0 ∧ ((r.num < 0) ≠ (b.num < 0)) then .ok (plus r b)
    else .ok r
  | .pow =>
    if b.den ≠ 1 then .error .exponent else
    if b.num < 0 ∧ a.num = 0 then .error .zero else .ok (powered a b.num)

theorem exact (op a b) : binary op a b = value op a b := by
  have add (x y) : plus x y = x+y := (Rat.add_def x y).symm
  have sub (x y) : minus x y = x-y := (Rat.sub_def x y).symm
  have mul (x y) : times x y = x*y := (Rat.mul_def x y).symm
  have sign (x : Rat) : x.num < 0 ↔ x < 0 := by rw [Rat.lt_iff]; simp
  cases op <;> simp [binary,value,add,sub,mul,divide,exponent,Rat.num_eq_zero,sign,mod,rem,
    and_comm,apply_ite (Except.ok (ε:=Fault))]

def round (n d : Nat) :=
  let q := n/d
  let r := n%d
  if 2*r > d ∨ 2*r = d ∧ q%2 = 1 then q+1 else q

theorem rounded (n d : Nat) (hd : 0 < d) :
    round n d = ThorValues.nearest (n/d) (n%d) d := by
  have h := Nat.mod_lt n hd
  simp only [round,ThorValues.nearest]
  split <;> split <;> first | omega | split <;> omega

end ThorHelperRatio
