import P3GeneralSourceObjects
import P3GeneralSourceArrayStorage
import P3Graph

namespace Production.Standard.General.Source.Raw.Objects
open PartC (Ref Value)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

inductive Fault where
  | invalidAllocator | allocationFailed | unsupportedType | invalidData
  | sizeOverflow | unsupportedReference | freeFailed
  deriving DecidableEq, Repr

-- Failure in the outer option leaves the source rule open. Only an
-- explicit library error can be observed as the error result of a call.
abbrev Read (α : Type) := ExceptT Fault Option α

def need {α : Type} (x : Option α) : Read α := ExceptT.mk (x.map Except.ok)

def plus (r : Ref) (i : Nat) : Ref := {r with offset := r.offset+i}

structure Region where
  base : Ref
  size : Nat
  align : Nat
  used : Nat
  deriving DecidableEq

def full (r : Ref) (z : Size) : Region := ⟨r,z.bytes,z.align,z.bytes⟩

structure Scan where
  todo : List (Ref × Ground)
  seen : List (Ref × Ground) := []
  regions : List Region
  -- Each live pointer has a source slot and a represented destination.
  links : List (Ref × Region) := []

def following (s : Scan) (field : Ref) (target : Region) : Scan :=
  {s with regions := target::s.regions, links := (field,target)::s.links}

def sequence (s : Scan) (base : Ref) (t : Ground) (i : Info) (n : Nat) : Scan :=
  if i.size.bytes == 0 then s else
  match i.form with
  | .plain .. => s
  | _ => {s with todo := s.todo ++ (List.range n).map fun j => (plus base (j*i.size.bytes),t)}

def word (v : Value) (i : Nat) := (Pilot.decode (bytesAt 8 v i 8 "int")).toInt

def pointerAt (v : Value) : Option (Option Ref) := do
  match (bytesAt 8 v 0 8 "pointer").references with
  | [(0,r)] => return some r
  | [] =>
    guard ((v.bits.take 8).all (· == 0))
    return none
  | _ => none

-- The ordinary dynamic header represents the default allocator by
-- zero metadata. Other allocator identities need a separate observation.
def descriptor (s : Scan) (p : Ref) (v : Value) (sz : Size)
    (elem : Option (Ground × Info)) (dynamic : Bool) : Read Scan := do
  let len := word v 8
  let cap := if dynamic then word v 16 else len
  if dynamic then
    if len < 0 || cap < len then throw .invalidData
    if word v 24 != 0 || word v 32 != 0 || v.references.any (·.1 ≥ 24) then return ← need none
  if len < 0 || cap.toNat*sz.bytes ≥ 2^63 then throw .sizeOverflow
  let size := cap.toNat*sz.bytes
  let used := len.toNat*sz.bytes
  let some r ← need (pointerAt v) | do
    if size != 0 then throw .invalidData
    return s
  let next := following s p ⟨r,size,sz.align,used⟩
  match elem with
  | some (t,i) => return sequence next r t i len.toNat
  | none => return next

def inspect (h : Heap) (table : Table) (s : Scan) (p : Ref) (t : Ground) : Read Scan := do
  let info ← need (table.lookup t)
  let n := info.size.bytes
  let (block,j) ← need (readable h (Graph.view n p) 0 n)
  if n == 0 then return s
  let image := bytesAt 8 block j n block.ty
  match info.form with
  | .plain .. => return s
  | .record ts =>
    if info.offsets.length != ts.length then return ← need none
    return {s with todo := s.todo ++ (info.offsets.zip ts).map fun (i,u) => (plus p i,u)}
  | .fixed count u => return sequence s p u (← need (table.lookup u)) count
  | .pointer u =>
    let some r ← need (pointerAt image) | return s
    let size := (← need (table.lookup u)).size
    let q := following s p (full r size)
    return {q with todo := q.todo ++ [(r,u)]}
  | .string k => descriptor s p image ⟨k,k⟩ none false
  | .slice u =>
    let i ← need (table.lookup u)
    -- An addressable local header records a byte extent, unlike an
    -- inline native descriptor which records the number of elements.
    if block.ty == "view" && j == 0 && block.bits.length == 16 then
      let w ← need (Slot.headerWindow block)
      if i.size.bytes == 0 || w.size % i.size.bytes != 0 then return ← need none
      let q := following s p ⟨w.base,w.size,i.size.align,w.size⟩
      return sequence q w.base u i (w.size / i.size.bytes)
    descriptor s p image i.size (some (u,i)) false
  | .dynamic u =>
    let i ← need (table.lookup u)
    descriptor s p image i.size (some (u,i)) true
  | _ => need none

def step (h : Heap) (table : Table) (s : Scan) : Option (Scan ⊕ Except Fault Scan) := do
  match s.todo with
  | [] => return .inr (.ok s)
  | (p,t)::rest =>
    if s.seen.contains (p,t) then return .inl {s with todo := rest}
    match ← (inspect h table {s with todo := rest, seen := (p,t)::s.seen} p t).run with
    | .ok q => return .inl q
    | .error e => return .inr (.error e)

def beginAt (table : Table) (t : Ground) (p : Ref) : Option Scan := do
  let info ← table.lookup t
  return {todo := [(p,t)],regions := [full p info.size]}

end Production.Standard.General.Source.Raw.Objects
