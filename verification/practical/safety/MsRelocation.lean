import MsBuffers

namespace Practical.Memory.Relocation
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Safety Practical.Cleanup Program
set_option autoImplicit false

open Buffers

def view (w : Window) (i n : Nat) (write : Bool) : Option Window :=
  if fits i n w.size ∧ (write → w.mutable) then
    some ⟨⟨w.base.object,w.base.generation,i+w.base.offset⟩,n,write,none⟩
  else none

theorem projection (w i n write) : view w i n write = w.project i n write := by
  simp [view,Window.project,fitsIff,Nat.add_comm i]

-- Obtain the new backing before invalidating the old one. This ordering
-- also covers allocators that recycle a physical address.
def replace (h : Heap) (prior : Option Window) (key t : Nat) (v : Value) :=
  let (w,k) := issue h key t v
  match prior with
  | none => (w,k)
  | some old => (w,retire k old.base)

theorem commute {h : Heap} {old : Window} (before : old.base.generation < h.next)
    (key t v) :
    replace h (some old) key t v = replaceBlock h old.base key t v := by
  simp [replace,allocated,replaceBlock,claim,retire,release,(Nat.ne_of_lt before).symm]

theorem generation {h : Heap} {old : Window} (fresh : Fresh h)
    (owned : old.owns h.shared) : old.base.generation < h.next := by
  obtain ⟨_,_,_,v,found,_⟩ := owned
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
  apply fresh (old.base,v)
  rw [eq]
  simp

def grow (h : Heap) (prior : Option Window) (v : Value) (need : Nat) (response : Option Nat) :
    Bool × Heap × Option Window × Value :=
  if v.bits.length < need then
    match response with
    | some key =>
      let padded := {v with bits := v.bits ++ List.replicate (need - v.bits.length) 0}
      let (w,k) := replace h prior key 0 padded
      (true,k,some w,padded)
    | none => (false,h,prior,v)
  else (true,h,prior,v)

theorem reserve {h prior v} (fresh : Fresh h) (back : Space.Backed h prior v)
    (need response) : grow h prior v need response = Space.reserve h prior v need response := by
  by_cases enough : need ≤ v.bits.length
  · simp [Space.reserve,grow,enough,Nat.not_lt.mpr enough]
  simp only [Space.reserve,grow,Nat.lt_of_not_le enough,enough,↓reduceIte]
  cases response with
  | none => rfl
  | some key =>
    cases prior with
    | none => rfl
    | some w =>
      simp [Space.replace,Space.extend,commute (generation fresh back.1)]

theorem oldViews {h : Heap} {w v} (fresh : Fresh h) (back : Space.Backed h (some w) v)
    (need response) (canGrow : v.bits.length < need → ∀ key, response = some key →
      Space.Accessible h (some w) ∧ Space.Grantable h key)
    {s} (same : sameAllocation w.base s.ptr.window.base) (ok : Inspect.ok h s) :
    let r := grow h (some w) v need response
    Inspect.ok r.2.1 s ↔ r.1 = false ∨ need ≤ v.bits.length := by
  rw [reserve fresh back]
  exact Growth.oldAlias back (Space.realizes canGrow) same ok

end Practical.Memory.Relocation
