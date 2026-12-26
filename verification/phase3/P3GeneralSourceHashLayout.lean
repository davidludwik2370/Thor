import P3GeneralSourceObjectRead
import P3GeneralService

namespace Production.Standard.General.Source.Raw.Hashing
open PartC (Ref Value)
open Resolved.Core
open Objects (Form Description Table Info)
open ThorInput (Bytes)
set_option autoImplicit false

inductive Error where
  | unsupported | cyclic | deep | invalid
  deriving DecidableEq

abbrev Read (α : Type) := ExceptT Error Option α

def need {α : Type} (x : Option α) : Read α := ExceptT.mk (x.map Except.ok)

-- The hash sees a pointer as an address, never as a schema edge.
-- Byte strings and ordinary slices still follow backing storage.
def classify (read : Description) : Description
  | .pointer .. | .native "rawptr" => some (.plain 8 8)
  | .native "any" | .native "cstring" | .native "cstring16" => none
  | .map .. | .set _ => some .unsupported
  | t => read t

-- The public library limits the active path to 128, independent of
-- the number of siblings or repeated references to a shared value.
def collect (read : Description) : Nat → List Ground → Ground → Read (List (Ground × Form))
  | 0,seen,t => if seen.contains t then pure [] else throw .deep
  | d+1,seen,t => do
    if seen.contains t then return []
    let f ← need (classify read t)
    if let .unsupported := f then throw .unsupported
    let rows ← (Objects.children f).mapM fun u => collect read d (t::seen) u
    return (t,f)::rows.flatten

def table (read : Description) (t : Ground) : Read Table := do
  let rows ← collect read 128 [] t
  need (Objects.layouts (rows.eraseDupsBy (fun x y => x.1 == y.1)))

-- An address is available only through the process layout. A missing
-- observation of one cannot be replaced with a logical object number.
structure Cell where
  loc : Option Ref
  image : Value

def part (c : Cell) (off n : Nat) : Read Cell := do
  if off+n > c.image.bits.length then return ← need none
  return ⟨c.loc.map (Objects.plus · off),bytesAt 8 c.image off n "field"⟩

def span (h : Heap) (v : Value) (count : Int) (width : Nat) : Read Cell := do
  if count < 0 || count.toNat*width ≥ 2^63 then throw .invalid
  let size := count.toNat*width
  let addr ← need (Objects.pointerAt v)
  if size == 0 then return ⟨addr,⟨"empty",[],[]⟩⟩
  let some r := addr | throw .invalid
  let (b,i) ← need (readable h (Graph.view size r) 0 size)
  return ⟨some r,bytesAt 8 b i size "data"⟩

def word (n : Nat) := (Pilot.encode (BitVec.ofNat 64 n)).bits

abbrev Addresses := Ref → Option Nat

def atom (addr : Addresses) (t : Ground) (v : Value) : Option Bytes := do
  let xs := v.bits
  let n := xs.length
  match t with
  | .pointer .. | .native "rawptr" =>
    let r ← Objects.pointerAt v
    let some p := r | return 7 :: word 0
    let a ← addr p
    guard (a != 0 && a < 2^64)
    return 7 :: word a
  | .native k =>
    guard v.references.isEmpty
    if k == "typeid" then return 8 :: xs
    if k == "bool" then return [0,(xs.any (· != 0)).toNat]
    if ["f16","f32","f64"].contains k then
      let payload := if xs == List.replicate (n-1) 0 ++ [128] then List.replicate n 0 else xs
      return [2,n] ++ payload
    let signed ← if k == "int" || k == "rune" then some true
      else if k == "uint" || k == "uintptr" then some false
      else (WordType.read k).map WordType.signed
    return [1,n,signed.toNat] ++ xs
  | _ => none

theorem pointer (addr : Addresses) (p : Ref) (t : Ground) (a : Nat)
    (found : addr p = some a) (fits : a != 0 && a < 2^64) :
    atom addr (.pointer false t) (Graph.pointer p) = some (7 :: word a) := by
  have observe : Objects.pointerAt (Graph.pointer p) = some (some p) := rfl
  simp [atom,observe,found,guard] at *
  rw [ite_eq_left fits]
  rfl

end Production.Standard.General.Source.Raw.Hashing
