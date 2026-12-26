import P3GeneralDecimal
import P3GeneralRendered

namespace Production.Standard.General.Resolved.Core.Text
open PartC Control Interpolation
set_option autoImplicit false

def extended (s : Spec) := "fFeEgG%mM".toList.contains s.verb

def accepts : Abi → Spec → Bool
  | .big k,s => Formatting.exactAllowed k s
  | .nativeWord _,s | .base .int,s => compatible .int s || extended s
  | .base t,s => compatible t s
  | _,_ => false

def canSize : Abi → Bool
  | .base .int | .nativeWord _ => true
  | _ => false

def decimalText (p : Site) (s : Spec) (width : Nat) (n : Numbers.Number) : Code :=
  if s.precision.any (· ≥ 2^63-401) && !"Tws".toList.contains s.verb &&
      !(n.kind == .rational && s.verb == 'v') then trap p "precision" else
  match Formatting.exact s width n with
  | some cs => values [.data (Calls.textChunk (ThorFrontResolve.spelling (String.ofList cs)))]
  | none => malformed "unsupported numeric format"

-- Preserve the spelling of T and the mathematical integer through
-- conversion. A 128-bit operand must not pass through int or f64.
def native (p : Site) (s : Spec) (width : Nat) (name : String) (n : Int) : Code :=
  if extended s then decimalText p s width (.whole n)
  else if s.verb == 'T' then
    let chars := ThorHelperText.layout {s.flags with numericZero := false} width
      ⟨[],name.toList,[]⟩
    values [.data (Calls.textChunk (ThorFrontResolve.spelling (String.ofList chars)))]
  else match render s width (.number n) with
    | some bs => values [.data (Calls.textChunk bs)]
    | none => malformed "unsupported integer format"

def widthValue : Item → Option Int
  | .data (.number i) => some i.toInt
  | .nativeWord w n => if w.fits n then some n else none
  | _ => none

-- Both expressions have already evaluated, once each. A direct exact
-- read gives a snapshot before the width expression can change a slot.
-- Use the width's own location for both errors, before narrowing.
def withWidth (p q : Site) (s : Spec) (x w : Item) : Code :=
  match widthValue w with
  | none => malformed "width type"
  | some i =>
    match Formatting.width (2^63-1) i with
    | none => trap q "width"
    | some n =>
      match x with
      | .big v => decimalText p s n v
      | .nativeWord t v =>
        if t.fits v then native p s n ((if t.signed then "i" else "u") ++ toString t.width) v
        else malformed "integer range"
      | .data (.number v) => native p s n "int" v.toInt
      | .data v => field p q s v i
      | _ => malformed "field type"

end Production.Standard.General.Resolved.Core.Text
