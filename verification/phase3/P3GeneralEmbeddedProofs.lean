import P3GeneralBigProofs

namespace Production.Standard.General.Resolved.Core
open PartC Control
set_option autoImplicit false

namespace Records

theorem fieldKind (k : Numbers.Kind) :
    embedded (.record (numericShape k)) = some k ∧
    fieldAbi (.record (numericShape k)) = .big k ∧
    16 ≤ (numericShape k).layout.width := by
  cases k <;> decide +kernel

-- User records retain their old permission rule. A private backend
-- representation can never turn a numeric field into a record API.
theorem publicChild (f : Calls.Field) (locks : List Nat) (plain : embedded f.ty = none) :
    readPart locks f = part locks f := by simp [readPart,plain]

theorem privateChild (f : Calls.Field) (locks : List Nat) (k : Numbers.Kind)
    (numeric : embedded f.ty = some k) :
    readPart locks f = .big k := by simp [readPart,fieldAbi,numeric]

theorem headerWindow {shape field w child slot}
    (parent : location shape field w = some child)
    (project : child.project 0 16 child.mutable = some slot) :
    sameAllocation slot.base w.base ∧ slot.owner = none ∧
    (slot.mutable → w.mutable) ∧
    w.base.offset ≤ slot.base.offset ∧ slot.base.offset + slot.size ≤ w.base.offset + w.size := by
  obtain ⟨first,_,write,left,right⟩ := cannotAmplify (projected parent).2.2
  obtain ⟨second,free,can,lo,hi⟩ := cannotAmplify project
  exact ⟨⟨second.1.trans first.1,second.2.trans first.2⟩,free,write ∘ can,
    Nat.le_trans left lo,Nat.le_trans hi right⟩

end Records

namespace Big
-- Packing a ticket in a field preserves both its allocation generation
-- and its exact data extent. No projection creates a new allocation.
theorem unpack (k : Numbers.Kind) (r : Ref) (n : Nat)
    (base : r.offset = 0) (pos : 0 < n) (fits : n < 2^63) :
    let h := header ⟨r,n,true,some 0⟩
    (Calls.encode (pack k h)).bind (fun v =>
      backing (bytesAt 8 v 0 16 "numeric owner")) = some (some ⟨r,n,true,some 0⟩) := by
  cases k <;> exact ownHeader r n base pos fits

theorem packedZero (k : Numbers.Kind) :
    (Calls.encode (pack k vacant)).bind (fun v =>
      backing (bytesAt 8 v 0 16 "numeric owner")) = some none := by
  cases k <;> decide +kernel

-- A whole-field write replaces the old reference, even if the old
-- and new tickets have the same address and different generations.
theorem packedGeneration (k : Numbers.Kind) (r : Ref) (n : Nat) {raw : Value} {i : Nat}
    (fits : i + (Records.numericShape k).layout.width ≤ raw.bits.length)
    (other : Ref) :
    let h := header ⟨r,n,true,some 0⟩
    let payload := (Calls.encode (pack k h)).getD vacant
    (0,other) ∈ (bytesAt 8 (Production.overwrite 8 raw i payload) i
      payload.bits.length k.name).references ↔ other = r := by
  intro h payload
  have ok : payload.bits.length = (Records.numericShape k).layout.width := by
    cases k <;> rfl
  have lower := (Records.fieldKind k).2.2
  rw [Records.roundtrip k.name (by omega) (by omega)]
  have refs : payload.references = [(0,r)] := by cases k <;> rfl
  simp [refs]
end Big
end Production.Standard.General.Resolved.Core
