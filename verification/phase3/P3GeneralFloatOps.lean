import P3GeneralValues

/- Finite native binary arithmetic. The exact value of each operand
   already reflects its own width. Do one rounding at each operation.
   The square-root decision compares integers on the scaled lattice,
   independently of the Lean host's floating operations. -/
namespace Production.Standard.General.Floating
set_option autoImplicit false

def Value.signed (x : Value) : Rat :=
  if x.negative then -x.magnitude else x.magnitude

def Value.flipped (x : Value) : Value := {x with negative := !x.negative}

def rootSignificand (n d : Nat) : Nat :=
  let r := (n/d).sqrt
  let middle := d*(2*r+1)^2
  if 4*n < middle ∨ (4*n = middle ∧ r%2 = 0) then r else r+1

-- The binade of a positive square root is floor(log2(x)/2).
-- Negative odd exponents require floor division, not truncation.
def rootMagnitude (q : Rat) (fmt : Width) : Rat :=
  let n := q.num.natAbs
  let d := q.den
  let estimate := (n.log2 : Int) - d.log2
  let below := n * 2^(-estimate).toNat < d * 2^estimate.toNat
  let high := (if below then estimate-1 else estimate) / 2
  let e := max (1 - fmt.top) high - fmt.fraction
  let sig := rootSignificand (n * 2^(2*(-e).toNat)) (d * 2^(2*e.toNat))
  Rat.divInt (sig * 2^e.toNat) (2^(-e).toNat)

def root (x : Value) : Option Value := do
  if x.magnitude == 0 then return x
  guard (!x.negative)
  let q := rootMagnitude x.magnitude x.width
  let v ← make q false x.width
  guard (v.magnitude == q)
  return v

def quotient (a b : Value) : Option Value := do
  guard (a.width == b.width && b.magnitude != 0)
  make (a.signed / b.signed) (a.negative != b.negative) a.width

def cast (width : Width) (x : Value) : Option Value :=
  make x.signed x.negative width

end Production.Standard.General.Floating

namespace Production.Standard.General.Resolved.Core
open PartC Control
set_option autoImplicit false

def realBinary (op : Calls.Op) (a b : Floating.Value) : Option Item := do
  guard (a.width == b.width)
  let x := a.signed
  let y := b.signed
  match op with
  | .add => return .floating (← Floating.make (x+y) (a.negative && b.negative) a.width)
  | .sub => return .floating (← Floating.make (x-y) (a.negative && !b.negative) a.width)
  | .mul => return .floating (← Floating.make (x*y) (a.negative != b.negative) a.width)
  | .eq => return .data (.flag (x == y))
  | .ne => return .data (.flag (x != y))
  | .lt => return .data (.flag (decide (x < y)))
  | .le => return .data (.flag (decide (x ≤ y)))
  | .gt => return .data (.flag (decide (x > y)))
  | .ge => return .data (.flag (decide (x ≥ y)))

-- Source int is signed and 64-bit on the modeled targets. Truncate
-- after binary rounding, using the represented value rather than its
-- shortest decimal display. Out-of-range conversions stay open.
def truncateWord (q : Rat) : Option (BitVec 64) := do
  let i := q.num.tdiv q.den
  guard (-2^63 ≤ i && i < 2^63)
  return BitVec.ofInt 64 i

def realResult (p : Site) : Option Item → Code
  | some v => values [v]
  | none => .action (.opaque p none (malformed "outside finite binary arithmetic"))

end Production.Standard.General.Resolved.Core
