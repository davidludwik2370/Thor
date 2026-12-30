import StorageResize
import P3GeneralSourceObjectRegions

/- Byte layout for typed places. Allocation offsets are measured relative
   to the aligned base, as in Raw.Objects. All products are mathematical
   naturals. A failing width, alignment or target-size check yields no
   evidence, even at the last address or for a zero-byte request. -/
namespace Practical.Storage
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.General.Source.Raw.Objects
set_option autoImplicit false

structure RegionView where
  path : AccessPath
  -- The initialized prefix can be smaller than the allocation window.
  used : Nat
  baseAlignment : Nat
  limit : Nat
  deriving DecidableEq

def Well (x : RegionView) :=
  x.used ≤ x.path.allocation.size ∧
  x.path.allocation.base.offset + x.path.allocation.size ≤ x.limit ∧
  0 < x.baseAlignment

def Safe (h : Heap) (x : RegionView) := Well x ∧ active h x.path

def representable (x : RegionView) (offset : Nat) (z : Size) : Prop :=
  offset + z.bytes ≤ x.used ∧ 0 < z.align ∧ z.align ∣ x.baseAlignment ∧
  z.align ∣ (x.path.allocation.base.offset + offset)

instance (x : RegionView) (offset : Nat) (z : Size) : Decidable (representable x offset z) := by
  unfold representable
  infer_instance

def projectAt (x : RegionView) (s : Slot) (route : Route) (offset : Nat)
    (z : Size) (write : Bool) : Option RegionView :=
  if representable x offset z then
    (x.path.borrow s route offset z.bytes write).map fun a =>
      ⟨a,z.bytes,x.baseAlignment,x.limit⟩
  else none

structure ProjectionOK (x y : RegionView) (s : Slot) (suffix : Route) (off : Nat)
    (z : Size) (wr : Bool) : Prop where
  fits : representable x off z
  via : x.path.borrow s suffix off z.bytes wr = some y.path
  base : y.path.allocation.base = plus x.path.allocation.base off
  extent : y.path.allocation.size = z.bytes
  prefixSize : y.used = z.bytes
  sameAlignment : y.baseAlignment = x.baseAlignment
  target : y.limit = x.limit
  permission : y.path.allocation.mutable = wr
  originPath : y.path.path = x.path.path ++ suffix

theorem project_ok {x y s suffix off z wr} (got : projectAt x s suffix off z wr = some y) :
    ProjectionOK x y s suffix off z wr := by
  unfold projectAt at got
  split at got
  · rename_i fits
    obtain ⟨a,made,rfl⟩ := Option.map_eq_some_iff.mp got
    refine ⟨fits,made,?_,?_,rfl,rfl,rfl,?_,?_⟩
    all_goals
      unfold AccessPath.borrow Window.project at made
      split at made
      · cases made; rfl
      · contradiction
  · contradiction

theorem project_safe {h x y s route off z wr} (ok : Safe h x)
    (got : projectAt x s route off z wr = some y) :
    Safe h y ∧ y.path.epoch = x.path.epoch ∧
    (y.path.allocation.mutable → x.path.allocation.mutable) ∧
    ¬y.path.release h ∧ ¬Vetting.legal h (.transfer y.path.allocation) ∧
    y.path.allocation.base.offset + z.bytes ≤ x.limit ∧
    z.align ∣ y.path.allocation.base.offset := by
  have item := project_ok got
  have fwd : Own.Source.Forward x.path y.path := .first item.via
  obtain ⟨_,epoch,cur,release,transfer,inside⟩ := Own.Source.forwarding fwd h
  have can : y.path.allocation.mutable → x.path.allocation.mutable := by
    obtain ⟨w,proj,eq⟩ := Option.map_eq_some_iff.mp item.via
    rw [← eq]
    exact (cannotAmplify proj).2.2.1
  have offEq : y.path.allocation.base.offset = x.path.allocation.base.offset + off :=
    congrArg Ref.offset item.base
  have fit := item.fits
  have bound : y.path.allocation.base.offset + z.bytes ≤ x.limit := by
    obtain ⟨lo,hi,_⟩ := ok.1
    have use := fit.1
    omega
  exact ⟨⟨⟨by simp [item.prefixSize,item.extent], by rw [item.extent,item.target];exact bound,
      by rw [item.sameAlignment];exact ok.1.2.2⟩,
    cur.mpr ok.2.1,inside ok.2.2⟩,epoch,can,release,transfer,bound,offEq.symm ▸ fit.2.2.2⟩

-- An intermediate field uses exactly the offset and type from the
-- resolved record. Using-promoted fields follow multiple such steps.
def member (table : Table) (fields : List Ground) (i : Nat) (cell : Ground)
    (x : RegionView) (s : Slot) (name : Site) (wr : Bool) : Option RegionView := do
  let info ← Production.Standard.General.Source.Raw.Objects.layout table (.record fields)
  let off ← info.offsets[i]?
  guard (fields[i]? = some cell)
  let shape ← table.lookup cell
  guard (info.size.bytes = x.used ∧ 0 < info.size.align ∧ info.size.align ∣ x.baseAlignment ∧
    info.size.align ∣ x.path.allocation.base.offset)
  projectAt x s [.field name] off shape.size wr

theorem member_exact {table fields i cell x s name wr y}
    (made : member table fields i cell x s name wr = some y) :
    ∃ parent off field, Production.Standard.General.Source.Raw.Objects.layout table (.record fields) = some parent ∧
      parent.offsets[i]? = some off ∧ fields[i]? = some cell ∧ table.lookup cell = some field ∧
      parent.size.bytes = x.used ∧ projectAt x s [.field name] off field.size wr = some y := by
  unfold member at made
  obtain ⟨p,hp,rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨off,loc,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,yes,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨field,ty,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,valid,done⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard] at yes valid
  exact ⟨p,off,field,hp,loc,yes,ty,valid.1,done⟩

inductive Embedded (t : Table) (x : RegionView) : RegionView → Prop
  | first {fields i cell s name wr y} :
    member t fields i cell x s name wr = some y → Embedded t x y
  | next {y fields i cell s name wr z} : Embedded t x y →
    member t fields i cell y s name wr = some z → Embedded t x z

theorem promoted {h t x y} (entry : Safe h x) (path : Embedded t x y) :
    Safe h y ∧ Own.Source.Forward x.path y.path ∧
    (y.path.allocation.mutable → x.path.allocation.mutable) := by
  induction path with
  | first made =>
    obtain ⟨_,_,_,_,_,_,_,_,got⟩ := member_exact made
    have result := project_safe entry got
    exact ⟨result.1,.first (project_ok got).via,result.2.2.1⟩
  | next _ made ih =>
    obtain ⟨_,_,_,_,_,_,_,_,got⟩ := member_exact made
    have result := project_safe ih.1 got
    exact ⟨result.1,.next ih.2.1 (project_ok got).via,ih.2.2 ∘ result.2.2.1⟩

-- Check the count even for zero-sized element types. Do not infer a
-- logical length by dividing by the machine width.
def portion (x : RegionView) (s : Slot) (z : Size) (len lo count : Nat) (wr : Bool) :=
  if len ≤ x.limit ∧ len*z.bytes = x.used ∧ lo+count ≤ len then
    projectAt x s [.item lo] (lo*z.bytes) ⟨count*z.bytes,z.align⟩ wr
  else none

theorem portion_ok {h x s z len lo count wr y} (entry : Safe h x)
    (made : portion x s z len lo count wr = some y) :
    lo + count ≤ len ∧ Safe h y ∧ y.used = count*z.bytes ∧
    y.path.allocation.base.offset = x.path.allocation.base.offset + lo*z.bytes ∧
    idOf y.path = idOf x.path ∧ y.path.allocation.owner = none ∧
    (wr → x.path.allocation.mutable) := by
  unfold portion at made
  split at made
  · rename_i range
    have data := project_ok made
    obtain ⟨safe,epoch,write,_,_,_,_⟩ := project_safe entry made
    have no : y.path.allocation.owner = none := by
      obtain ⟨v,part,p⟩ := Option.map_eq_some_iff.mp data.via
      rw [← p]
      exact (cannotAmplify part).2.1
    refine ⟨range.2.2,safe,data.prefixSize,congrArg Ref.offset data.base,?_,no,?_⟩
    · exact identity_eq.mpr ⟨by rw [data.base]; rfl,epoch⟩
    · rw [← data.permission]; exact write
  · contradiction

def scaled (length copies bound : Nat) : Option Nat :=
  if length*copies ≤ bound then some (length*copies) else none

theorem scaled_exact {length copies bound result} :
    scaled length copies bound = some result ↔
    result = length*copies ∧ result ≤ bound := by
  unfold scaled
  split <;> simp_all <;> grind

end Practical.Storage
