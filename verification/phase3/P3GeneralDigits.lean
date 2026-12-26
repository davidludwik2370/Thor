import P3ExactNumber

namespace Production.Standard.General.Exact
open PartC Numbers
set_option autoImplicit false

-- Parse exact text independently from the bounded decimal literal reader.
-- A prefix or sign cannot introduce a digit separator.
def sign : List Char → Int × List Char
  | '+'::cs => (1,cs)
  | '-'::cs => (-1,cs)
  | cs => (1,cs)

def radix (c : Char) : Option Nat :=
  match c with
  | 'b' | 'B' => some 2
  | 'o' | 'O' => some 8
  | 'd' | 'D' => some 10
  | 'z' | 'Z' => some 12
  | 'x' | 'X' => some 16
  | _ => none

def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

def digits (base : Nat) (cs : List Char) : Option (List Nat) := do
  let (rev,ok) ← cs.foldlM (fun (rev,ok) c => do
    if c == '_' then
      guard ok
      return (rev,false)
    let d ← digit c
    guard (d < base)
    return (d::rev,true)) (([] : List Nat),false)
  guard (ok || cs.isEmpty)
  return rev.reverse

def decode (base : Nat) (ns : List Nat) := ns.foldl (fun x d => x*base+d) 0

def whole (cs : List Char) (limit : Option Nat := none) : Option Int := do
  let (s,raw) := sign cs
  let (base,tail) := match raw with
    | '0'::c::xs => match radix c with
      | some b => (b,xs)
      | none => (10,raw)
    | _ => (10,raw)
  let ns ← digits base tail
  let count := (ns.dropWhile (· == 0)).length
  guard (!ns.isEmpty && limit.all (fun k => max 1 count ≤ k))
  return s * decode base ns

structure Decimal where
  polarity : Int
  before : List Nat
  after : List Nat
  cycle : List Nat
  scale : Int

def cut (p : Char → Bool) (cs : List Char) : List Char × Option (List Char) :=
  let start := cs.takeWhile (fun c => !p c)
  (start,(cs.drop start.length).tail?)

def decimal (cs : List Char) : Option Decimal := do
  let (s,xs) := sign cs
  let (mantissa,e) := cut (fun c => c == 'e' || c == 'E') xs
  let scale ← match e with
    | none => some 0
    | some es => do
      let (pol,raw) := sign es
      let ds ← digits 10 raw
      guard (!ds.isEmpty)
      pure (pol * (decode 10 ds : Int))
  let (is,frac) := cut (· == '.') mantissa
  let i ← digits 10 is
  let (fs,rep) := cut (· == '(') (frac.getD [])
  let f ← digits 10 fs
  let r ← match rep with
    | none => some []
    | some rs => do
      guard (rs.getLast? == some ')')
      let ds ← digits 10 rs.dropLast
      guard (!ds.isEmpty)
      pure ds
  guard (!(i ++ f ++ r).isEmpty)
  return ⟨s,i,f,r,scale⟩

def Decimal.exact (d : Decimal) : Rat :=
  let chunks := if d.cycle.isEmpty then 1 else 10^d.cycle.length - 1
  let n := decode 10 (d.before ++ d.after) * chunks + decode 10 d.cycle
  let e := d.scale - (d.after.length : Int)
  Rat.divInt (d.polarity * (n : Int) * 10^e.toNat) ((chunks : Int) * 10^(-e).toNat)

-- In the source spelling the budget applies to each expanded part
-- *before* reduction. Do not construct an unbounded power to test it.
def Decimal.cost (d : Decimal) : Nat × Nat :=
  let xs := (d.before ++ d.after).dropWhile (· == 0)
  let n := (xs.reverse.dropWhile (· == 0)).length
  let e := d.scale - (d.after.length : Int) + ((xs.length - n : Nat) : Int)
  if n = 0 then (1,1) else (n + e.toNat, 1 + (-e).toNat)

def Decimal.source (d : Decimal) (budget : Nat) : Option Numbers.Number := do
  guard (d.cycle.isEmpty && d.cost.1 ≤ budget && d.cost.2 ≤ budget)
  if ((d.before ++ d.after).all (· == 0)) then return .fraction 0
  return .fraction d.exact

def literal (budget : Nat) (kind : Kind) (cs : List Char) : Option Numbers.Number := do
  if let some n := whole cs (some budget) then return ← Numbers.Number.rebuild kind n 1
  guard (kind == .rational)
  (← decimal cs).source budget

def parse (maxExponent : Nat) (kind : Kind) (cs : List Char) : Option Numbers.Number := do
  if let some n := whole cs then return ← Numbers.Number.rebuild kind n 1
  guard (kind == .rational)
  let (ns,ds) := cut (· == '/') cs
  if let some den := ds then return ← Numbers.Number.rebuild .rational (← whole ns) (← whole den)
  let d ← decimal cs
  guard (d.scale.natAbs ≤ maxExponent)
  return .fraction d.exact

def text (maxExponent : Nat) (kind : Kind) (raw : List Char) : Numbers.Number × Bool :=
  match parse maxExponent kind raw with
  | some n => (n,true)
  | none => (if kind = .integer then .whole 0 else .fraction 0,false)

theorem tooBig {d : Decimal} {budget}
    (h : budget < d.cost.1 ∨ budget < d.cost.2) : d.source budget = none := by
  rcases h with h | h <;> simp [Decimal.source,Nat.not_le.mpr h,guard]

theorem malformed {maxExponent kind raw} (h : parse maxExponent kind raw = none) :
    (text maxExponent kind raw).1.asRat = 0 ∧ (text maxExponent kind raw).2 = false := by
  cases kind <;> simp [text,h,Numbers.Number.asRat] <;> rfl

end Production.Standard.General.Exact
