import P3GeneralStorage

/- Physical storage of a resolved source type. The type parameter is
   intentional. A canonical source identity and its native layout are
   different things. Equal byte sizes do not authorize a conversion. -/
namespace Production.Standard.General
open PartC
set_option autoImplicit false

structure Representation (α : Type) where
  source : α
  name : String
  width : Nat

-- This is a representation of a typed value. The other components of
-- validity (e.g. which tags of an enum are possible) belong to typing.
structure Bits {α : Type} (t : Representation α) where
  raw : Value
  tag : raw.ty = t.name
  size : raw.bits.length = t.width

structure Cell {α : Type} (t : Representation α) where
  region : Window
  size : region.size = t.width

-- Do not derive a logical length by dividing by a stride. The same
-- construction works for zero-sized elements and empty borrowed views.
structure Elements {α : Type} (t : Representation α) where
  view : Sequence
  fits : view.Fits
  width : view.stride = t.width

variable {α : Type} {t : Representation α}

def Elements.cut (a : Elements t) (i j : Int) : Option (Elements t) :=
  match h : a.view.cut i j with
  | none => none
  | some b => some ⟨b,(Sequence.borrowed h).2.2.2.2.2.1,
      (Sequence.cutExact.mp h).2.2.2.2.2.trans a.width⟩

def Elements.atIndex (a : Elements t) (native : Bool) (index : Int) : Option (Cell t) :=
  if native && index < 0 then none else
    let i := Calls.position a.view.count index
    match h : a.view.cut i (i+1) with
    | none => none
    | some b => some ⟨b.backing,by
        have one : i + 1 - i = 1 := by omega
        rw [(Sequence.borrowed h).2.2.2.2.1,(Sequence.cutExact.mp h).2.2.2.2.1,one,a.width]
        simp⟩

theorem Elements.select (a : Elements t) (native : Bool) (index : Int) :
    (a.atIndex native index).map Cell.region =
      (a.view.checked native .item [index]).map Sequence.backing := by
  unfold atIndex Sequence.checked
  simp only [List.any_cons,List.any_nil,Bool.or_false]
  split
  · rfl
  · simp only [Sequence.select]
    split <;> rename_i hit <;> exact congrArg (Option.map Sequence.backing) hit.symm

theorem Elements.valid (a : Elements t) (native : Bool) (i : Int) :
    (a.atIndex native i).isSome ↔
    (if native then 0 else -(a.view.count : Int)) ≤ i ∧ i < (a.view.count : Int) := by
  have eq := congrArg Option.isSome (a.select native i)
  simp only [Option.isSome_map] at eq
  rw [eq]
  exact Sequence.element a.fits native i

-- Field selection follows a resolved layout offset. A protected path
-- cannot grant mutable access by projecting through another field.
def Cell.project (x : Cell t) (child : Representation α) (offset : Nat)
    (writable : Bool) : Option (Cell child) :=
  match hit : x.region.project offset child.width (writable && x.region.mutable) with
  | none => none
  | some w => some ⟨w,by
    unfold Window.project at hit
    split at hit
    · cases hit
      rfl
    · contradiction⟩

theorem Cell.path {parent : Cell t} {child : Representation α} {c : Cell child}
    {offset writable} (hit : parent.project child offset writable = some c) :
    sameAllocation c.region.base parent.region.base ∧ c.region.owner = none ∧
    c.region.base.offset = parent.region.base.offset + offset ∧
    c.region.mutable = (writable && parent.region.mutable) ∧
    offset + child.width ≤ t.width := by
  unfold project at hit
  split at hit
  · contradiction
  · rename_i w built
    cases hit
    unfold Window.project at built
    split at built
    · rename_i h
      cases built
      exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,parent.size ▸ h.1⟩
    · contradiction

-- Operations enter the existing machine. The legality of an attempted
-- access is checked against the heap at that step, never an earlier heap
-- captured while computing the destination.
def Cell.read {S : Type} (x : Cell t) (p : Site) (resume : Value → S) :
    Flow.Instruction S := .load p x.region 0 t.width t.name resume

def Cell.write {S : Type} (x : Cell t) (p : Site) (rhs : Bits t) (resume : S) :
    Flow.Instruction S := .store p x.region 0 rhs.raw resume

theorem Cell.accesses (m : Flow.Machine) (h : Heap) (x : Cell t) (p : Site)
    (rhs : Bits t) (read : Value → m.Control) (written : m.Control) :
    (∃ e, Flow.perform m h (x.read p read) = .inr e ∧
      e.site = some p ∧ e.access = some (.read x.region 0 t.width) ∧ e.after.1 = h) ∧
    (∃ e, Flow.perform m h (x.write p rhs written) = .inr e ∧
      e.site = some p ∧ e.access = some (.write x.region 0 t.width)) := by
  constructor
  · exact ⟨_,rfl,rfl,rfl,rfl⟩
  · refine ⟨_,rfl,rfl,?_⟩
    change some (Vetting.Access.write x.region 0 rhs.raw.bits.length) = _
    rw [rhs.size]

theorem Cell.readableExactly (h : Heap) (x : Cell t) :
    Vetting.legal h (.read x.region 0 t.width) ↔ x.region.present h.shared := by
  unfold Vetting.legal readable Window.present
  cases hit : h.shared.objects.lookup (origin x.region.base) with
  | none => simp [hit]
  | some v =>
    by_cases valid : x.region.base.offset + x.region.size ≤ v.bits.length
    · simp [hit,guard,valid,← x.size]
    · simp [hit,guard,valid,show (failure : Option Unit) = none from rfl]

theorem Cell.writableExactly (h : Heap) (x : Cell t) :
    Vetting.legal h (.write x.region 0 t.width) ↔
      x.region.mutable ∧ x.region.present h.shared :=
  and_congr_right fun _ => x.readableExactly h

-- Specialize without changing the reader's address arithmetic, target
-- encoding, or the actual source machine's access events.
def int64 : Representation Calls.Ty := ⟨.int,"int",8⟩
def intElements (w : Window) : Elements int64 :=
  ⟨.integers w,Sequence.intFits w,rfl⟩
def word (i : BitVec 64) : Bits int64 :=
  ⟨Pilot.encode i,rfl,by simp [Pilot.encode,int64]⟩

theorem intIndex (w : Window) (native : Bool) (i : Int) :
    ((intElements w).atIndex native i).map Cell.region =
      Calls.checkedWindow native w .item [i] :=
  ((intElements w).select native i).trans (Sequence.intAgreement w native .item [i])

theorem intAccess (c : Cell int64) (p : Site) (i : BitVec 64) (s : Calls.State)
    (fs : Calls.Package) (vs todo pending outer) :
    let f := {s.frame with scopes := ⟨todo,pending⟩::outer}
    (s.frame.stack = .view c.region :: vs →
      Calls.advance s (.load p) todo pending outer fs =
      some (c.read p fun v => ⟨{f with stack := .number (Pilot.decode v) :: vs},s.saved⟩)) ∧
    (s.frame.stack = .number i :: .view c.region :: vs →
      Calls.advance s (.store p) todo pending outer fs =
      some (c.write p (word i) ⟨{f with stack := vs},s.saved⟩)) :=
  Calls.ItemPlace.access s fs p c.region i vs todo pending outer c.size

end Production.Standard.General
