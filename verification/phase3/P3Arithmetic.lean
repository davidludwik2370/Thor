import P3Arrangement

/- Source operations are fixed before choosing between a host evaluation
   and execution in the program. Arm selection on untyped constants uses
   Choice.exactPower instead of this fixed-width calculation. -/
namespace Production.Standard.Calls.Arithmetic
open PartC
set_option autoImplicit false

inductive Op where
  | add | sub | mul | power
  deriving DecidableEq

def named : String → Option Op
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "**" => some .power
  | _ => none

-- Recursion on the declared bit width. There is no limit on the
-- magnitude of an exponent other than the type itself.
def digits {w : Nat} (x : BitVec w) : Nat → Nat → BitVec w
  | 0,_ => 1
  | k+1,n =>
    if n == 0 then 1 else
      let half := digits x k (n/2)
      if n%2 == 0 then half*half else half*half*x

def signedPower {w : Nat} (base exponent : BitVec w) : Option (BitVec w) :=
  if exponent.msb then none else some (digits base w exponent.toNat)

def word (op : Op) (x y : BitVec 64) : Option (BitVec 64) :=
  match op with
  | .add => some (x+y)
  | .sub => some (x-y)
  | .mul => some (x*y)
  | .power => signedPower x y

-- Flatten only the named leaves. Every name must resolve to an
-- eligible arithmetic type in the catalogue of the declaration.
-- The bound counts distinct record definitions in an acyclic layout.
def leaves (c : Catalogue) : Nat → Shape → Option (List Nat)
  | 0,_ => none
  | n+1,s => do
    let fields ← c.fields s
    let pieces ← fields.mapM fun f => do
      if f.key == "_" then return []
      match f.ty with
      | .int => return [f.offset]
      | .record t => return (← leaves c n t).map (f.offset + ·)
      | _ => none
    return pieces.flatten

structure Format where
  shape : Shape
  offsets : List Nat

def describe (c : Catalogue) (s : Shape) : Option Format := do
  let offsets ← leaves c (c.records.length+1) s
  guard (!offsets.isEmpty)
  return ⟨s,offsets⟩

def lane (v : Value) (off : Nat) := Pilot.decode (bytesAt 8 v off 8 "int")

def component (op : Op) (lhs rhs : Value) (dst : ThorInput.Bytes) (off : Nat) :
    Option ThorInput.Bytes := do
  let result ← word op (lane lhs off) (lane rhs off)
  return dst.take off ++ (Pilot.encode result).bits ++ dst.drop (off+8)

-- Both operands have already been evaluated. An invalid exponent
-- leaves no partially updated destination.
def fields (op : Op) (fmt : Format) (lhs rhs : Value) : Option Value := do
  let layout := fmt.shape.layout
  let initial := List.replicate layout.width 0
  let out ← fmt.offsets.foldlM (component op lhs rhs) initial
  return ⟨layout.identity,out,[]⟩

end Production.Standard.Calls.Arithmetic
