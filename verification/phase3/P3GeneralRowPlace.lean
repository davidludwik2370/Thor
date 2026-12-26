import P3GeneralRowTransfer
import P3GeneralWriteProofs

namespace Production.Standard.General.Resolved.Core.Transfer
open PartC Control Contracts.Containers
set_option autoImplicit false

-- The destination can be a slot inside a larger allocation. Copy the
-- two words and their relocation, never the pointed-to elements.
def available (storage : Value) (i : Nat) : Bool :=
  decide (i+16 ≤ storage.bits.length) &&
  (storage.references.all fun (j,_) => decide (j+8 ≤ i ∨ i+16 ≤ j)) &&
  (Nested.decode 0 true (bytesAt 8 storage i 16 "slice-header") == some Grow.nil)

def install (h : Heap) (place : Ref) (storage : Value) (q : Receipt) : Option Value := do
  guard (q.atSlot == place && available storage place.offset && Flow.endable h q.owner)
  let raw ← image q
  return Production.overwrite 8 storage place.offset raw

def receive (h : Heap) (place : Ref) (storage : Value) (q : Receipt) : Option Window :=
  claimAt h place (bytesAt 8 storage place.offset 16 "slice-header") q

theorem layout {q : Receipt} {raw}
    (made : image q = some raw) :
    raw.ty = "slice-header" ∧ raw.bits.length = 16 ∧
    ∀ entry ∈ raw.references, entry.1 + 8 ≤ raw.bits.length := by
  unfold image at made
  obtain ⟨_,encoded,made⟩ := Option.bind_eq_some_iff.mp made
  cases made
  unfold Nested.encode at encoded
  obtain ⟨_,_,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  cases encoded
  have flag : Rights.granted (view q) = false := by simp [Rights.granted,view]
  simp only [Rights.mark,flag,Bool.false_eq_true,↓reduceIte]
  refine ⟨trivial,rfl,?_⟩
  intro entry present
  obtain rfl := List.mem_singleton.mp present
  exact Nat.le.intro (k := 8) rfl

-- Round trip with no assumption on the surrounding bytes. In
-- particular the offset is relative to the enclosing allocation.
theorem atDestination {h} {q : Receipt} {storage}
    (ready : Authority.CanEnd h q.owner)
    (aligned : q.bytes % 8 = 0) (fits : q.bytes < 2^63)
    (empty : available storage q.atSlot.offset) :
    ∃ modified, install h q.atSlot storage q = some modified ∧
      modified.bits.length = storage.bits.length ∧
      receive h q.atSlot modified q = some q.owner := by
  obtain ⟨raw,made,ok⟩ := Option.bind_eq_some_iff.mp (restore ready aligned fits)
  obtain ⟨tag,size,refs⟩ := layout made
  have room : q.atSlot.offset + raw.bits.length ≤ storage.bits.length := by
    rw [size]
    have inside := empty
    simp [available] at inside
    exact inside.1.1
  have receipt := Records.exactWrite (by decide : 0 < 8) room refs
  rw [size,tag] at receipt
  refine ⟨Production.overwrite 8 storage q.atSlot.offset raw,?_,overwriteSize 8 storage raw _ room,?_⟩
  · simp [install,empty,Flow.endableIff,ready,made,guard]
  · unfold receive
    rw [receipt]
    exact ok

theorem blocked {h} {place : Ref} {storage q}
    (busy : available storage place.offset = false) :
    install h place storage q = none := by simp [install,busy,guard]

-- The declaration determines the guard and the formal target.
-- The actual exit determines whether a write happened. The caller
-- supplies the physical position and the independent entry owner.
theorem withTransfer {p x d h w} {dst : Destination}
    (body : Contracts.Rows.Checked p x d)
    (kind : d.clause.kind = .take) (target : d.destination = some dst.path)
    (whole : Authority.CanEnd h w)
    (room : Contracts.Rows.delivered (x.actions d.input.binder) → dst.room)
    (separate : ∀ row ∈ dst.items, ¬sameAllocation row.base w.base)
    (aligned : w.size % 8 = 0) (fits : w.size < 2^63) :
    ∃ k next, Contracts.Rows.applyInsert h w dst (x.actions d.input.binder) = some (k,next) ∧
      (d.active (Contracts.Rows.outcome x) = false → k = h ∧ next = dst) ∧
      (d.active (Contracts.Rows.outcome x) = true → ∀ place : Ref, ∀ storage,
        available storage place.offset →
        ∃ t written, w.owner = some t ∧
          let q := capture place w (t+1)
          next.items = dst.items ++ [q.owner] ∧
          install k place storage q = some written ∧
          receive k place written q = some q.owner ∧
          ∀ oldSlot raw, claimAt k oldSlot raw (capture oldSlot w t) = none) := by
  obtain ⟨k,next,applied,done⟩ := Contracts.Rows.insert body kind target whole room separate
  refine ⟨k,next,applied,fun off => ⟨(failed done off).1,(failed done off).2.1⟩,?_⟩
  intro on place storage empty
  obtain ⟨t,owner,sequence,_,claim,expired,_⟩ := sent place done on aligned fits
  obtain ⟨_,_,usable⟩ := Option.bind_eq_some_iff.mp claim
  have ready := (exactClaim.mp usable).2.2.2.1
  obtain ⟨value,write,_,read⟩ := atDestination ready aligned fits empty
  exact ⟨t,value,owner,sequence,write,read,expired⟩

end Production.Standard.General.Resolved.Core.Transfer
