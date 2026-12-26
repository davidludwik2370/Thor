import P3RichLayout

namespace Production.Standard.General.Formatting
open Interpolation
set_option autoImplicit false

-- A magnitude and a decimal scale. The sign is taken before rounding.
def nearestEven (n d : Nat) : Nat :=
  let q := n/d
  let twice := n%d*2
  if twice < d ∨ (twice = d ∧ q%2 = 0) then q else q+1

theorem lowerTie (n d : Nat) (even : n/d%2 = 0) (tie : n%d*2 = d) :
    nearestEven n d = n/d := by simp [nearestEven,tie,even]
theorem upperTie (n d : Nat) (odd : n/d%2 = 1) (tie : n%d*2 = d) :
    nearestEven n d = n/d + 1 := by simp [nearestEven,tie,odd]

def rounded (q : Rat) (scale : Int) :=
  nearestEven (q.num.natAbs * 10^scale.toNat) (q.den * 10^(-scale).toNat)

def placePoint (n decimals : Nat) (trim dot : Bool) : List Char × List Char :=
  let ds := digits 10 false n
  let padded := List.replicate (decimals+1 - ds.length) '0' ++ ds
  let point := padded.length - decimals
  let frac := padded.drop point
  let tail := if trim then (frac.reverse.dropWhile (· == '0')).reverse else frac
  (padded.take point, if dot || !tail.isEmpty then '.'::tail else [])

-- Compare exactly with the next lower power of ten at the digit
-- length difference. Correct once more when rounding carries.
def exponent (q : Rat) : Int :=
  if q.num = 0 then 0 else
    let a := (digits 10 false q.num.natAbs).length
    let b := (digits 10 false q.den).length
    let count := (a : Int) - b
    if q.num.natAbs * 10^(b-a) < q.den * 10^(a-b) then count-1 else count


end Production.Standard.General.Formatting

namespace Production.Standard.General.Floating
open Formatting Interpolation
set_option autoImplicit false

-- Parameters of the native IEEE formats. Subnormals use the spacing
-- of the smallest normal binade. Precision counts the hidden bit.
inductive Width where
  | half | single | double
  deriving BEq, DecidableEq

def Width.fraction : Width → Nat
  | .half => 10 | .single => 23 | .double => 52

def Width.top : Width → Int
  | .half => 15 | .single => 127 | .double => 1023

def Width.digits : Width → Nat
  | .half => 5 | .single => 9 | .double => 17

-- Finite magnitudes, including subnormals. Work with integer ratios
-- throughout, independent of the float type of the machine running Lean.
-- A zero magnitude has no sign here. Handle a lexical minus separately.
def round (q : Rat) (fmt : Width := .double) : Option Rat := do
  if q.num == 0 then return 0
  let n := q.num.natAbs
  let d := q.den
  let estimate := (n.log2 : Int) - d.log2
  let below := n * 2^(-estimate).toNat < d * 2^estimate.toNat
  let high := if below then estimate-1 else estimate
  guard (high ≤ fmt.top)
  let e := max (1 - fmt.top) high - fmt.fraction
  let sig := nearestEven (n * 2^(-e).toNat) (d * 2^e.toNat)
  guard (e < fmt.top - fmt.fraction || sig < 2^(fmt.fraction+1))
  return Rat.divInt (sig * 2^e.toNat) (2^(-e).toNat)

structure Candidate where
  coeff : Nat
  power : Int
  deriving DecidableEq

def Candidate.value (c : Candidate) : Rat :=
  Rat.divInt (c.coeff * 10^c.power.toNat) (10^(-c.power).toNat)

-- At each precision check the nearest point followed by the other
-- neighbor. The interval can be asymmetric at a binade boundary.
def choose (fmt : Width) (v : Rat) (a b : Candidate) :=
  if round a.value fmt == some v then some a
  else if round b.value fmt == some v then some b else none

def trial (fmt : Width) (v : Rat) (e : Int) : Option Candidate := do
  let n := v.num.natAbs * 10^(-e).toNat
  let d := v.den * 10^e.toNat
  let a := nearestEven n d
  let b := if a = n/d then a+1 else a-1
  choose fmt v ⟨a,e⟩ ⟨b,e⟩

def search (fmt : Width) (v : Rat) : Nat → Int → Option Candidate
  | 0,_ => none
  | n+1,e => trial fmt v e <|> search fmt v n (e-1)

def shortest (fmt : Width) (v : Rat) := search fmt v fmt.digits (exponent v)

def display (negative : Bool) (c : Candidate) : String :=
  let ds := digits 10 false c.coeff
  let e := (ds.length : Int) - 1 + c.power
  let sci := decide (e < -4 ∨ e ≥ 6)
  let p := if sci then c.power-e else c.power
  let (whole,frac) := placePoint (c.coeff * 10^p.toNat) (-p).toNat true false
  let suffix := if sci then
    ['e',if e < 0 then '-' else '+'] ++ (if e.natAbs < 10 then ['0'] else []) ++
      digits 10 false e.natAbs else []
  String.ofList ((if negative then ['-'] else []) ++ whole ++ frac ++ suffix)

-- Only a checked conversion can produce a value. An unsupported
-- representation must remain a missing derivation, never print a default.
structure Value where
  width : Width
  magnitude : Rat
  negative : Bool
  decimal : Candidate
  selected : shortest width magnitude = some decimal

def make (q : Rat) (minusZero := false) (fmt : Width := .double) : Option Value := do
  let v ← round q fmt
  if h : (shortest fmt v).isSome then
    return ⟨fmt,v, decide (q.num < 0) || (minusZero && q == 0), (shortest fmt v).get h,
      (Option.some_get h).symm⟩
  else none

def Value.text (x : Value) := display x.negative x.decimal
def render (q : Rat) (fmt : Width := .double) := (make q false fmt).map Value.text

theorem roundTrip {fmt v a b c} (h : choose fmt v a b = some c) : round c.value fmt = some v := by
  unfold choose at h
  split at h
  · rename_i hit
    cases h
    exact beq_iff_eq.mp hit
  · split at h
    · rename_i hit
      cases h
      exact beq_iff_eq.mp hit
    · contradiction

theorem recover {fmt v e c n} (h : search fmt v n e = some c) : round c.value fmt = some v := by
  induction n generalizing e with
  | zero => contradiction
  | succ n ih =>
    rw [search] at h
    cases attempt : trial fmt v e with
    | none => exact ih (e := e-1) (by simpa [attempt] using h)
    | some candidate =>
      have same : candidate = c := by simpa [attempt] using h
      subst c
      unfold trial at attempt
      exact roundTrip attempt

theorem stable (x : Value) : round x.decimal.value x.width = some x.magnitude :=
  recover x.selected

end Production.Standard.General.Floating
