import P3GeneralTextHeaderProofs

namespace Production.Standard.General.Resolved.Core.Records
open PartC Control
set_option autoImplicit false

-- Reading the complete written region restores the entire logical
-- representation, including the order and multiplicity of relocations.
-- No assumption on the previous contents or on the containing layout.
theorem exactWrite {width i : Nat} {dst src : Value} (positive : 0 < width)
    (fits : i + src.bits.length ≤ dst.bits.length)
    (inside : ∀ pair ∈ src.references, pair.1 + width ≤ src.bits.length) :
    bytesAt width (Production.overwrite width dst i src) i src.bits.length src.ty = src := by
  have bits : ((Production.overwrite width dst i src).bits.drop i).take src.bits.length = src.bits := by
    let pre := dst.bits.take i
    let rest := src.bits ++ dst.bits.drop (i+src.bits.length)
    have preLen : pre.length = i := by simp [pre, Nat.min_eq_left (show i ≤ dst.bits.length by omega)]
    have skip : (pre ++ rest).drop i = rest := by
      rw [← preLen]
      exact List.drop_left
    simp only [Production.overwrite,List.append_assoc]
    rw [skip]
    exact List.take_left
  unfold bytesAt
  rw [bits,overwriteSize width dst src i fits]
  change Value.mk _ _ (List.filterMap _ (List.filter _ dst.references ++ List.filterMap _ src.references)) = _
  rw [List.filterMap_append]
  congr 1
  suffices drop : ∀ xs : List (Nat × Ref),
      (xs.filter fun (j,_) => decide (src.bits.isEmpty ∨ j + width ≤ i ∨ i + src.bits.length ≤ j)).filterMap
        (fun (j,r) => if 0 < width ∧ i ≤ j ∧ j + width ≤ i + src.bits.length ∧ j + width ≤ dst.bits.length
          then some (j-i,r) else none) = [] by
    rw [drop,List.nil_append]
    generalize src.references = xs at inside ⊢
    induction xs with
    | nil => rfl
    | cons a tail ih =>
      rcases a with ⟨j,r⟩
      have full : j + width ≤ src.bits.length := inside (j,r) (by simp)
      have rest := ih (fun pair mem => inside pair (by simp [mem]))
      simp only [List.filterMap_cons,positive,full,and_self,ite_true]
      have shifted : i + j + width ≤ i + src.bits.length := by omega
      have total : i + j + width ≤ dst.bits.length := by omega
      simpa [positive,shifted,total] using rest
  intro xs
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨j,r⟩ mem
  have h := (List.mem_filter.mp mem).2
  simp [List.isEmpty_iff] at h
  have outside : ¬(0 < width ∧ i ≤ j ∧ j + width ≤ i + src.bits.length ∧
      j + width ≤ dst.bits.length) := by
    rcases h with empty | _ | _
    · rw [empty]; simp; omega
    · omega
    · omega
  simp only [outside,ite_false]

-- Any field layout, arbitrary surrounding bytes and arbitrary
-- source reference. A subsequent projection loses release authority.
theorem stringField {dst : Value} {i : Nat} (name : String) (w : Window)
    (fits : i + 16 ≤ dst.bits.length) (count : w.size < 2^63) :
    let f : Calls.Field := ⟨name,i,.info .text⟩
    (store dst (f,.textOwner w)).bind (fun v => project v f) =
      some (.textOwner (imageView w)) := by
  let raw : Value := ⟨"string",List.replicate 8 0 ++
    (Pilot.encode (BitVec.ofNat 64 w.size)).bits,[(0,w.base)]⟩
  have enc : Calls.encode (.textOwner w) = some raw := by
    simp [Calls.encode,guard,count,raw]
  let packed := Rights.mark w raw
  have len : packed.bits.length = 16 := by
    unfold packed Rights.mark
    split <;> first | rfl | rw [List.length_set]; rfl
  have size : i + packed.bits.length ≤ dst.bits.length := len.symm ▸ fits
  have inner : ∀ pair ∈ packed.references, pair.1 + 8 ≤ packed.bits.length := by
    rw [len]
    unfold packed Rights.mark
    split <;> simp [raw]
  have savedValue : Rights.encode (.textOwner w) = some packed := by simp [Rights.encode,enc,packed]
  have tag : packed.ty = "string" := by unfold packed Rights.mark; split <;> rfl
  have saved : store dst (⟨name,i,.info .text⟩,.textOwner w) =
      some (Production.overwrite 8 dst i packed) := by
    simp [store,savedValue,guard,tag,
      show (Calls.Ty.info .text).native = "string" by rfl,
      show (Calls.Ty.info .text).width = 16 by rfl,len,fits]
  have atSlot := exactWrite (width := 8) (by decide) size inner
  have original := Text.headerRoundtrip w count
  rw [enc,Option.bind_some] at original
  dsimp only
  rw [saved,Option.bind_some]
  unfold project
  rw [overwriteSize _ _ _ _ size]
  simp only [show (Calls.Ty.info .text).width = 16 by rfl,fits,guard,ite_true]
  rw [tag, len] at atSlot
  change Text.readHeader (Rights.strip (bytesAt 8 (Production.overwrite 8 dst i packed)
    i 16 "string")) = _
  rw [atSlot, (Rights.unmark w raw rfl).1]
  exact original

end Production.Standard.General.Resolved.Core.Records
