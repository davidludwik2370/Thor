import P3Nodes

/- Mathematical numbers are independent of any Odin digit buffer or
   helper-process address. Division by zero must be distinguished from
   Lean's total division. Conversion from an untyped decimal starts
   from the original characters and never rounds through a float. -/
namespace Production.Standard.Numbers
open PartC
set_option autoImplicit false

inductive Kind where
  | integer | rational
  deriving DecidableEq, Repr

inductive Number where
  | whole (value : Int)
  | fraction (value : Rat)
  deriving DecidableEq, Repr

def Kind.read : String → Option Kind
  | "Integer" => some .integer
  | "Rational" => some .rational
  | _ => none

def Kind.name : Kind → String
  | .integer => "Integer"
  | .rational => "Rational"

def Number.kind : Number → Kind
  | .whole _ => .integer
  | .fraction _ => .rational

def Number.display : Number → String
  | .whole v => toString v
  | .fraction v => toString v.num ++ "/" ++ toString v.den

def Number.asRat : Number → Rat
  | .whole n => Rat.ofInt n
  | .fraction q => q

def Number.rebuild (tag : Kind) (numerator denominator : Int) : Option Number := do
  match tag with
  | .integer => guard (denominator == 1); return .whole numerator
  | .rational => guard (denominator != 0); return .fraction (Rat.divInt numerator denominator)

def Number.part (k : String) : Number → Option Number
  | .whole _ => none
  | .fraction r =>
    match k with
    | "numerator" => some (.whole r.num)
    | "denominator" => some (.whole r.den)
    | _ => none

-- Operate on code points. The optimized String parser is opaque in
-- the kernel. Count fractional places before dropping leading zeros.
def magnitude (cs : List Char) : Option Nat := do
  guard (!cs.isEmpty && cs.length ≤ 16000000)
  cs.foldlM (fun n c => do
    guard ('0' ≤ c && c ≤ '9')
    return n * 10 + (c.toNat - 48)) 0

def literal (k : Kind) (text : String) : Option Number := do
  let whole := text.toList.takeWhile (· != '.')
  guard (!whole.isEmpty)
  match text.toList.drop whole.length with
  | [] => Number.rebuild k (← magnitude whole) 1
  | '.'::ds =>
    guard (k == .rational && !ds.isEmpty && ds.length < 16000000)
    Number.rebuild k (← magnitude (whole ++ ds)) (10 ^ ds.length)
  | _ => none

-- Negative integers have infinitely many leading ones. Work on the
-- finite complement of negative operands, not a fixed-width Int64.
def band : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a ^^^ (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def unary (op : String) (x : Number) : Option Number :=
  match op,x with
  | "+",_ => some x
  | "-",.whole a => some (.whole (-a))
  | "-",.fraction a => some (.fraction (-a))
  | "~",.whole a => some (.whole (~~~a))
  | _,_ => none

-- % uses a truncating quotient. %% needs the sign of the divisor
-- and is a floor quotient for either sign, including negative divisors.
def integer (op : String) (a b : Int) : Option Int := do
  match op with
  | "+" => return a+b
  | "-" => return a-b
  | "*" => return a*b
  | "/" => guard (b != 0); return a.tdiv b
  | "%" => guard (b != 0); return a.tmod b
  | "%%" => guard (b != 0); return a - b * a.fdiv b
  | "**" => guard (b ≥ 0); return a ^ b.toNat
  | "<<" => guard (b ≥ 0 && b < 2^63); return a <<< b.toNat
  | ">>" => guard (b ≥ 0); return a >>> b.toNat
  | "&" => return band a b
  | "&~" => return band a (~~~b)
  | "|" => return ~~~(band (~~~a) (~~~b))
  | "~" => return a + b - 2 * band a b
  | _ => none

def rational (op : String) (a b : Rat) : Option Rat := do
  match op with
  | "+" => return a+b
  | "-" => return a-b
  | "*" => return a*b
  | "/" => guard (b != 0); return a/b
  | "%" | "%%" =>
    guard (b != 0)
    let q := a / b
    let n := if op == "%" then q.num.tdiv q.den else q.floor
    return a - b * Rat.ofInt n
  | "**" =>
    guard (b.den == 1 && (a != 0 || b.num ≥ 0))
    return a ^ b.num
  | _ => none

def binary (op : String) : Number → Number → Option Number
  | .whole a,.whole b => (integer op a b).map .whole
  | .fraction a,.fraction b => (rational op a b).map .fraction
  | _,_ => none

def compare (op : String) (a b : Number) : Option Bool := do
  guard (a.kind == b.kind)
  let x := a.asRat
  let y := b.asRat
  match op with
  | "==" => return x == y
  | "!=" => return x != y
  | "<" => return decide (x < y)
  | ">" => return decide (x > y)
  | "<=" => return decide (x ≤ y)
  | ">=" => return decide (x ≥ y)
  | _ => none

theorem sameDomain {op x y z} (ok : binary op x y = some z) :
    x.kind = y.kind ∧ z.kind = x.kind := by
  cases x <;> cases y <;> simp [binary] at ok <;>
    obtain ⟨_,_,rfl⟩ := ok <;> exact ⟨rfl,rfl⟩

theorem neverDivideByZero (op : String) (div : op ∈ ["/","%","%%"]) (x : Number) :
    binary op x (.whole 0) = none ∧ binary op x (.fraction 0) = none := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at div
  rcases div with rfl | rfl | rfl <;> cases x <;> simp [binary,rational,integer,guard]

end Production.Standard.Numbers
