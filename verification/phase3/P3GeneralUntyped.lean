import P3GeneralCore
import P3GeneralExact

/- A constant does not have the width of a variable. Keep a separate
   sort for integral expressions, decimal expressions and conditions.
   Only the consumer of a constant may request a machine representation.
   In particular, prior decimal operations do not observe binary rounding. -/
namespace Production.Standard.General.Untyped
open PartC Resolved.Core
set_option autoImplicit false

inductive Scalar where
  | whole (n : Int)
  | decimal (q : Rat) (minusZero : Bool := false)
  | flag (b : Bool)

def number : Scalar → Option Rat
  | .whole n => some n
  | .decimal v _ => some v
  | .flag _ => none

def negative : Scalar → Bool
  | .whole n => decide (n < 0)
  | .decimal q sign => decide (q < 0) || (q == 0 && sign)
  | .flag _ => false

def dec (q : Rat) (minusZero : Bool) : Scalar := .decimal q (q == 0 && minusZero)

def unary : String → Scalar → Option Scalar
  | "!", .flag b => some (.flag (!b))
  | "-", .whole n => some (.whole (-n))
  | "-", .decimal q sign => some (dec (-q) (!sign))
  | "+", x => if (number x).isSome then some x else none
  | _, _ => none

def binary (k : Calls.Op) (x y : Scalar) : Option Scalar := do
  match k,x,y with
  | .eq,.flag a,.flag b => return .flag (a == b)
  | .ne,.flag a,.flag b => return .flag (a != b)
  | .add,.whole a,.whole b => return .whole (a+b)
  | .sub,.whole a,.whole b => return .whole (a-b)
  | .mul,.whole a,.whole b => return .whole (a*b)
  | _,_,_ =>
    let a ← number x
    let b ← number y
    return match k with
      | .add => dec (a+b) (negative x && negative y)
      | .sub => dec (a-b) (negative x && !negative y)
      | .mul => dec (a*b) (negative x != negative y)
      | .eq => .flag (a == b)
      | .ne => .flag (a != b)
      | .lt => .flag (decide (a < b))
      | .le => .flag (decide (a ≤ b))
      | .gt => .flag (decide (a > b))
      | .ge => .flag (decide (a ≥ b))

inductive Target where
  | integer | floating (fmt : Floating.Width) | boolean
  deriving BEq

def natural : Scalar → Target
  | .whole _ => .integer
  | .decimal .. => .floating .double
  | .flag _ => .boolean

def convert : Target → Scalar → Option Item
  | .boolean,.flag b => some (.data (.flag b))
  | .integer,x => do
    let q ← number x
    guard (q.den == 1)
    let n := q.num
    guard (-(2^63 : Int) ≤ n && n < 2^63)
    return .data (.number (BitVec.ofInt 64 n))
  | .floating fmt,x => do
    let q ← number x
    let v ← Floating.make q (negative x) fmt
    guard (v.magnitude != 0 || q == 0)
    return .floating v
  | _,_ => none

def defaultValue (x : Scalar) := convert (natural x) x

theorem checkedRange (n : Int) :
    (defaultValue (.whole n)).isSome ↔ -(2^63 : Int) ≤ n ∧ n < 2^63 := by
  simp [defaultValue,natural,convert,guard,number,failure] <;> grind

theorem exactIntermediate (a b : Int) :
    (binary .add (.whole a) (.whole b) >>= fun x => binary .sub x (.whole b)) =
      some (.whole a) := by
  simp [binary]

theorem combined (a b : Rat) (s t : Bool) :
    (binary .add (.decimal a s) (.decimal b t) >>= number) = some (a+b) := by
  rfl

theorem convertsOnce {fmt} {x : Scalar} {v : Floating.Value}
    (ok : convert (.floating fmt) x = some (.floating v)) :
    ∃ q, number x = some q ∧ Floating.make q (negative x) fmt = some v ∧
      (v.magnitude = 0 → q = 0) := by
  simp only [convert] at ok
  obtain ⟨q,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w,got,rest⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard] at rest
  split at rest <;> simp_all [failure] <;> grind

end Production.Standard.General.Untyped
