import P3OutputText

namespace Production.Delivery.Child.Output
set_option autoImplicit false

def digit (n : Nat) := 48 ≤ n && n ≤ 57

def magnitude (ds : Tape) : Nat :=
  ds.foldl (fun n d => n * 10 + (d-48)) 0

-- Keep numeric syntax, including a negative sign on zero. An integral
-- float or an overflowing positive integer is not a serde_json u64.
structure Numeric where
  negative : Bool
  whole : Tape
  fraction : Option Tape
  scale : Option Int

def Numeric.offset (n : Numeric) : Option Nat :=
  let v := magnitude n.whole
  if !n.negative && n.fraction.isNone && n.scale.isNone && v < 2^64 then some v else none

-- Overflow to f64 infinity is a parse failure in the pinned reader.
-- Round-to-nearest switches at the midpoint between max finite and
-- 2^1024. Compare normalized decimal digits, never expand an exponent.
def Numeric.finite (n : Numeric) :=
  let f := n.fraction.getD []
  let sig := (n.whole ++ f).dropWhile (· == 48)
  let places := (sig.length : Int) - f.length + n.scale.getD 0
  sig.isEmpty || places < 309 || (places == 309 &&
    magnitude ((sig.take 309) ++ List.replicate (309-sig.length) 48) < 2^1024 - 2^970)

def digits (ns : Tape) : Option (Tape × Tape) := do
  let ds := ns.takeWhile digit
  guard (!ds.isEmpty)
  return (ds,ns.drop ds.length)

def exponent : Tape → Option (Int × Tape)
  | 43::ns => do
    let (ds,left) ← digits ns
    return (magnitude ds,left)
  | 45::ns => do
    let (ds,left) ← digits ns
    return (-Int.ofNat (magnitude ds),left)
  | ns => do
    let (ds,left) ← digits ns
    return (magnitude ds,left)

def number (raw : Tape) : Option (Numeric × Tape) := do
  let (neg,ns) := match raw with
    | 45::ns => (true,ns)
    | _ => (false,raw)
  let (ds,tail) ← digits ns
  guard (ds.length == 1 || ds.head? != some 48)
  let (frac,after) ← match tail with
    | 46::rest => do
      let (fs,after) ← digits rest
      pure (some fs,after)
    | _ => pure (none,tail)
  let (power,left) ← match after with
    | 69::rest | 101::rest => do
      let (exp,left) ← exponent rest
      pure (some exp,left)
    | _ => pure (none,after)
  let n : Numeric := ⟨neg,ds,frac,power⟩
  guard n.finite
  return (n,left)

theorem offsetShape {n : Numeric} {v : Nat} :
    n.offset = some v ↔ n.negative = false ∧ n.fraction = none ∧ n.scale = none ∧
      v = magnitude n.whole ∧ v < 2^64 := by
  simp [Numeric.offset,and_assoc]
  intro _ _ _
  constructor
  · rintro ⟨d,rfl⟩; exact ⟨rfl,d⟩
  · rintro ⟨rfl,d⟩; exact ⟨d,rfl⟩

end Production.Delivery.Child.Output
