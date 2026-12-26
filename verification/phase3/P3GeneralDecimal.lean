import P3GeneralBinary
import P3ExactNumber

/- Logical numbers never pass through the machine integer or floating
   representation to compute digits, a scale, a carry or a sign. -/
namespace Production.Standard.General.Formatting
open PartC ThorHelperText Interpolation
set_option autoImplicit false

def fixed (s : Spec) (q : Rat) : Field :=
  let precision := s.precision.getD 3
  let percent := s.verb == '%'
  let n := rounded q (precision + (if percent then 2 else 0) : Nat)
  let (whole,frac) := placePoint n precision false false
  ⟨Interpolation.sign s q.num,whole,frac ++ (if percent then ['%'] else [])⟩

def scientific (s : Spec) (q : Rat) : Field :=
  let short := s.verb == 'g' || s.verb == 'G'
  let requested := if short then max 1 (s.precision.getD (digits 10 false q.num.natAbs).length)
                   else (s.precision.getD 6)+1
  let e := exponent q
  let k := rounded q ((requested : Int) - 1 - e)
  let carry := decide (k ≥ 10^requested)
  let n := if carry then k/10 else k
  let place := if carry then e+1 else e
  let exp := !short || place < -4 || place ≥ (s.precision.map (max 1) |>.getD 6 : Nat)
  let shift := if exp then 0 else place
  let decimalPlaces := (requested : Int)-1-shift
  let (whole,frac) := placePoint (n*10^(-decimalPlaces).toNat)
    decimalPlaces.toNat short false
  let letter := if s.verb == 'G' || s.verb == 'E' then 'E' else 'e'
  let suffix := if exp then [letter,if place < 0 then '-' else '+'] ++
    (if place.natAbs < 10 then ['0'] else []) ++ digits 10 false place.natAbs else []
  ⟨Interpolation.sign s q.num,whole,frac ++ suffix⟩

-- Scale before rounding, with YiB as the last named unit. A
-- rounded 1024 at one scale never triggers another unit change.
def quantity (s : Spec) (n : Int) : Field :=
  let steps := (List.range 8).foldl (fun i _ =>
    if n.natAbs ≥ 1024^(i+1) then i+1 else i) 0
  let lower := ["b","kib","mib","gib","tib","pib","eib","zib","yib"]
  let upper := ["B","KiB","MiB","GiB","TiB","PiB","EiB","ZiB","YiB"]
  let name := (if s.verb == 'M' then upper else lower)[steps]?.getD ""
  let digits := s.precision.getD (if steps == 0 then 0 else 2)
  let f := fixed {s with precision := some digits} (Rat.divInt n (1024^steps))
  {f with tail := f.tail ++ (if s.alternate then [' '] else []) ++ name.toList}

def exactAllowed (k : Numbers.Kind) (s : Spec) : Bool :=
  let grammar := match k with
    | .integer => "vswTdibozxXfFeEgG%mM".toList.contains s.verb
    | .rational => "vswTfFeEgG%".toList.contains s.verb &&
        (!"gG".toList.contains s.verb || s.precision.isSome)
  grammar && (!s.flags.grouping ||
    (if k == .integer then "vdifFeEgG%mM" else "fFeEgG%").toList.contains s.verb)

def exactField (s : Spec) (v : Numbers.Number) : Option Field := do
  guard (exactAllowed v.kind s)
  if "fF%".toList.contains s.verb then return fixed s v.asRat
  if "eEgG".toList.contains s.verb then return scientific s v.asRat
  if s.verb == 'T' then return ⟨[],v.kind.name.toList,[]⟩
  if s.verb == 'w' then
    let body := match v with
      | .whole n => "Integer(" ++ toString n ++ ")"
      | .fraction r => "Rational(" ++ toString r.num ++ ", " ++ toString r.den ++ ")"
    return ⟨[],body.toList,[]⟩
  if s.verb == 's' then return ⟨[],v.display.toList,[]⟩
  match v with
  | .whole n =>
    if "mM".toList.contains s.verb then return quantity s n
    return Interpolation.integer s n
  | .fraction r =>
    return ⟨Interpolation.sign s r.num,digits 10 false r.num.natAbs,'/'::digits 10 false r.den⟩

def width (maximum : Nat) (i : Int) : Option Nat :=
  if 0 ≤ i ∧ i ≤ maximum then some i.toNat else none

theorem checked {limit i n} (ok : width limit i = some n) : i = (n : Int) ∧ n ≤ limit := by
  unfold width at ok
  split at ok <;> simp_all <;> omega

def exact (s : Spec) (n : Nat) (x : Numbers.Number) : Option (List Char) := do
  let field ← exactField s x
  let precise := x.kind == .integer && s.precision.isSome && "vdibozxX".toList.contains s.verb
  let numeric := !"sTw".toList.contains s.verb
  return layout {s.flags with
    integerPrecision := precise
    numericZero := s.flags.numericZero && numeric} n field

end Production.Standard.General.Formatting
