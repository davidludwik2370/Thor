import P3GeneralRecords

namespace Production.Standard.General.Resolved.Core.Records
open PartC
set_option autoImplicit false

-- A writable replacement is exactly one complete header in the parent.
-- This also covers paths through arbitrarily many inline records.
theorem slotInBounds {s : Calls.Shape} {path : List Calls.Field} {i : Nat}
    (atSlot : slot s path = some i) : i + 16 ≤ s.layout.width := by
  induction path generalizing s i with
  | nil => contradiction
  | cons f rest ih =>
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp atSlot
    simp [guard,failure] at ok
    have bound := (Bool.and_eq_true_iff.mp ok).2
    simp only [decide_eq_true_eq] at bound
    cases et : f.ty <;> simp [et] at h
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
      simp at eq
      simp [et,Calls.Ty.width] at bound
      exact eq ▸ bound
    · obtain ⟨j,next,eq⟩ := Option.bind_eq_some_iff.mp h
      simp at eq
      have tail := ih next
      simp [et,Calls.Ty.width] at bound
      omega

-- Direct projection and nested projection retain exactly the protected
-- byte offsets in that field. This test is independent of field order.
theorem keepsChild {f : Calls.Field} {child : Calls.Shape} {i : Nat} (locks : List Nat)
    (kind : f.ty = .record child) (withinChild : i + 8 ≤ child.layout.width) :
    (((part locks f |> split).map (·.2)).getD []).contains i =
      locks.contains (f.offset + i) := by
  let insideChild := (locks.filter (inside f)).map (· - f.offset)
  have eq : ((part locks f |> split).map (·.2)).getD [] = insideChild := by
    simp only [part,kind,qualify]
    cases h : (locks.filter (inside f)).map (· - f.offset) <;> simp [split,insideChild,h]
  rw [eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,insideChild,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨j,⟨mem,fit⟩,offset⟩
    simp [inside] at fit
    rwa [show f.offset + i = j by omega]
  · intro h
    exact ⟨f.offset + i,⟨h,by simp [inside,kind,Calls.Ty.width]; omega⟩,by omega⟩

end Production.Standard.General.Resolved.Core.Records
