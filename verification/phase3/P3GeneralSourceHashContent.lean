import P3GeneralSourceHashLayout

namespace Production.Standard.General.Source.Raw.Hashing
open PartC (Ref Value)
open Resolved.Core
open ThorInput (Bytes)
set_option autoImplicit false

-- Each recursive call receives its ancestors, never previously visited
-- siblings. The pair is essential when a record and its first field
-- occupy the same address.
abbrev Frame := Ref × Ground

def walk (h : Heap) (addr : Addresses) (rows : Objects.Table) :
    Nat → List Frame → Bool → Ground → Cell → Read Bytes
  | 0,_,_,_,_ => throw .deep
  | d+1,seen,root,t,c => do
    let info ← need (rows.lookup t)
    let v := c.image
    if v.bits.length != info.size.bytes then return ← need none
    if c.loc.any (fun p => seen.contains (p,t)) then throw .cyclic
    let stack := (c.loc.toList.map fun r => (r,t)) ++ seen
    let next := walk h addr rows d stack false
    let seq := fun (u : Ground) (stride count : Nat) (a : Cell) => do
      if u == .native "u8" then
        return (if root then [] else 11 :: word count) ++ a.image.bits
      let content ← (List.range count).mapM fun i => do
        next u (← part a (i*stride) stride)
      return 10 :: word count ++ content.flatten
    match info.form with
    | .plain .. => need (atom addr t v)
    | .record fields =>
      if fields.length != info.offsets.length then return ← need none
      let content ← (fields.zip info.offsets).mapM fun (u,off) => do
        let sub ← need (rows.lookup u)
        next u (← part c off sub.size.bytes)
      return 12 :: word fields.length ++ content.flatten
    | .fixed n u => seq u (← need (rows.lookup u)).size.bytes n c
    | .string w =>
      let n := Objects.word v 8
      let a ← span h v n w
      return (if root then [] else [9,w] ++ word n.toNat) ++ a.image.bits
    | .slice u | .dynamic u =>
      let n := Objects.word v 8
      if let .dynamic _ := info.form then
        if Objects.word v 16 < n then throw .invalid
      let width := (← need (rows.lookup u)).size.bytes
      seq u width n.toNat (← span h v n width)
    | _ => need none

-- Convert the outer value only. Inline record fields and descriptor
-- backings are read later at their actual width and logical length.
def image (rows : Objects.Table) (t : Ground) (x : Item) : Option Value := do
  match t,x with
  | .slice elem,.data (.view w) =>
    let stride := (← rows.lookup elem).size.bytes
    guard (stride > 0 && w.size % stride == 0 && w.size / stride < 2^63)
    return ⟨"view",word 0 ++ word (w.size / stride),[(0,w.base)]⟩
  | .dynamic (.native "int"),.buffer w n =>
    guard (w.size % 8 == 0 && w.size / 8 < 2^63 && n < 2^63)
    return Grow.header w n
  | .fixed ..,.array _ => return ⟨"array",← Slot.image x,[]⟩
  | _,.data (.record v) => return v
  | .native "string",.data v => Calls.encode v
  | _,_ => Scalars.image (← Body.reprOf t) x

def content (read : Objects.Description) (addr : Addresses) (h : Heap)
    (t : Ground) (x : Item) : Read Bytes := do
  let rows ← table read t
  if let (.native "string",.data (.record v)) := (t,x) then
    if v.ty != "string" || !v.references.isEmpty then return ← need none
    return v.bits
  let raw ← need (image rows t x)
  walk h addr rows 128 [] true t ⟨none,raw⟩

end Production.Standard.General.Source.Raw.Hashing
