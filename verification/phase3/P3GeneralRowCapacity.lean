import P3GeneralReserveFrame

/- The live prefix of an owning row list. The header image is computed
   from the owner. A ticket never comes from inspecting the row bytes.
   Only positions below length are owners. A popped slot beyond length
   may still contain stale pointer bytes. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Lists
open PartC Control
set_option autoImplicit false

def cell (raw : Value) (i : Nat) : Value := bytesAt 8 raw (i*16) 16 "slice-header"

def physical (w : Window) := image (capture w.base w 0)

def Shape (v : Value) (xs : List Window) :=
  xs.length * 16 ≤ v.bits.length ∧ v.bits.length % 16 = 0 ∧ v.bits.length < 2^63

def Separate (xs : List Window) := xs.Pairwise fun a b => ¬sameAllocation a.base b.base

structure Loaded (h : Heap) (storage : Option Window) (v : Value) (xs : List Window) : Prop where
  backing : Space.Backed h storage v
  shape : Shape v xs
  unique : Separate xs
  owned : ∀ w ∈ xs, Authority.CanEnd h w ∧ Space.apart storage w
  packed : ∀ (i : Nat) (w : Window), xs[i]? = some w → physical w = some (cell v i)

-- The next owner is new to this collection. Aliasing either another
-- entry or the list itself is invalid before any movement takes place.
structure Incoming (h : Heap) (storage : Option Window) (xs : List Window) (w : Window) : Prop where
  full : Authority.CanEnd h w
  aligned : w.size % 8 = 0
  fits : w.size < 2^63
  outside : Space.apart storage w
  separate : ∀ u ∈ xs, ¬sameAllocation u.base w.base

variable {h k : Heap} {storage next : Option Window} {v out : Value} {xs : List Window}
  {w : Window} {i need : Nat} {ok : Bool}

theorem initial (h : Heap) : Loaded h none Space.vacant [] :=
  ⟨rfl,by unfold Shape; decide +kernel,by simp [Separate],by simp,by simp⟩

theorem reserved (bound : Loaded h storage v xs)
    (step : Space.Reserve h storage v (need*16) ok k next out)
    (size : need*16 < 2^63) : Loaded k next out xs := by
  refine ⟨(Space.preserved bound.backing step).1,?_,bound.unique,?_,?_⟩
  · obtain ⟨count,width,fit⟩ := bound.shape
    cases step with
    | grow short =>
      unfold Shape
      rw [Space.extent (Nat.le_of_lt short)]
      exact ⟨by omega,by omega,size⟩
    | _ => exact bound.shape
  · intro row mem
    obtain ⟨owner,other⟩ := bound.owned row mem
    obtain ⟨held,away,_⟩ := Space.frame owner other step
    exact ⟨held,away⟩
  · intro index row hit
    have short := (List.getElem?_eq_some_iff.mp hit).choose
    have le := bound.shape.1
    rw [bound.packed index row hit]
    exact congrArg some (Space.prefixKept step 8 (index*16) 16 "slice-header" (by omega)).symm

theorem retained (arg : Incoming h storage xs w)
    (step : Space.Reserve h storage v need ok k next out) :
    Incoming k next xs w ∧ k.shared.objects.lookup w.base = h.shared.objects.lookup w.base := by
  obtain ⟨held,other,same,_⟩ := Space.frame arg.full arg.outside step
  exact ⟨⟨held,arg.aligned,arg.fits,other,arg.separate⟩,same⟩

def slotAt (h : Heap) (outer : Window) (index : Nat) : Transfer.Slot :=
  freeze h ⟨{outer.base with offset := index*16},16,true,none⟩

theorem position {outer : Window} (back : Space.Backed h (some outer) v)
    (valid : i * 16 + 16 ≤ v.bits.length) :
    (slotAt h outer i).contents h = some v := by
  have base : Production.origin (slotAt h outer i).part.base = outer.base := by
    have zero := back.1.1
    change {outer.base with offset := 0} = outer.base
    exact congrArg (fun offset => {outer.base with offset}) zero.symm
  exact Binding.atEntry.mpr ⟨rfl,rfl,by rw [base]; exact back.2,valid⟩

-- Recovery uses the same owner's authority at the new position.
-- A borrowed alias to the former list cell is never retargeted.
theorem regain {outer : Window} (bound : Loaded h (some outer) v xs)
    (entry : xs[i]? = some w) :
    ∃ t, w.owner = some t ∧
      let s := slotAt h outer i
      recover s h (capture s.part.base w t) = some w := by
  obtain ⟨ix,row⟩ := List.getElem?_eq_some_iff.mp entry
  have mem : w ∈ xs := row ▸ List.getElem_mem ix
  have whole := (bound.owned w mem).1
  obtain ⟨t,hold,_⟩ := whole.1.2.2.1
  let s := slotAt h outer i
  let q := capture s.part.base w t
  have owner : q.owner = w := by
    have write := whole.1.2.1
    change Window.mk w.base w.size true (some t) = w
    rw [← write,← hold]
  have cap := bound.shape.1
  have contents : s.contents h = some v := position bound.backing (by omega)
  have encoded : image q = some (cell v i) := bound.packed i w entry
  have limits : q.bytes % 8 = 0 ∧ q.bytes < 2^63 := by
    have someHeader := encoded
    unfold image Nested.encode at someHeader
    obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp someHeader
    obtain ⟨_,test,_⟩ := Option.bind_eq_some_iff.mp ok
    simp [guard,failure,view,Receipt.owner,Nested.stride] at test
    exact ⟨test.1,of_decide_eq_true test.2⟩
  have arrived := restore (q := q) (owner.symm ▸ whole) limits.1 limits.2
  rw [encoded,owner] at arrived
  refine ⟨t,hold,?_⟩
  change recover s h q = _
  unfold recover
  rw [contents]
  exact arrived

end Production.Standard.General.Resolved.Core.Transfer.Lists
