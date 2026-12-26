import P3GeneralTyped
import P3GatherProofs

namespace Production.Standard.General.Resolved.Core.Spread
open PartC Control Calls.Gather
set_option autoImplicit false

-- The empty contribution is the identity. A filtered visit supplies
-- no batch at all. The rank of each entry is preserved by flattening.
theorem contributions (dest : Shape) (visits : List (List Item)) :
    combine dest (visits.map (Item.contribution dest)) = some visits.flatten := by
  have mapped (xs : List (List Item)) :
      (xs.map (Item.contribution dest)).mapM (part dest) = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons,part,ih]
  cases visits with
  | nil => rfl
  | cons x xs =>
    change List.flatten <$> ((x::xs).map (Item.contribution dest)).mapM (part dest) = _
    rw [mapped]
    rfl

theorem ordered (dest : Shape) (before after : List (List Item)) :
    combine dest ((before ++ after).map (Item.contribution dest)) =
      some (before.flatten ++ after.flatten) := by
  rw [contributions,List.flatten_append]

-- A map entry is one pair even when both components are numerically equal.
theorem mapEntries (xs : Rows) :
    (xs.map (entry (some .pairs))).mapM (tableRow .pairs) = some xs := by
  induction xs with
  | nil => rfl
  | cons kv xs ih =>
    rcases kv with ⟨k,v⟩
    have one : tableRow .pairs (entry (some .pairs) (k,v)) = some (k,v) := rfl
    simp [List.mapM_cons,one,ih]

theorem mapOverwrite (xs : Rows) :
    let entries := appendRows (some .pairs) [] xs
    storageImage (some .pairs) (xs.map (entry (some .pairs))) =
      some (image (some .pairs) entries) ∧
    entries.Pairwise (fun a b => a.1 ≠ b.1) ∧
    ∀ k, entries.lookup k = latest k none xs := by
  refine ⟨by simp only [storageImage,mapEntries]; rfl,noDuplicates rfl (by simp) _,?_⟩
  exact lookupLast rfl [] xs

theorem domain {dest t answer} (ok : result dest t = some answer) :
    ∃ src, source t = some src ∧ spreadable dest src ∧ answer = .contribution dest := by
  unfold result at ok
  obtain ⟨src,mem,rest⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨src,mem,?_⟩
  by_cases h : spreadable dest src <;> simp [guard,h] at rest
  · exact ⟨h,rest.symm⟩
  · contradiction

theorem dynamicExtent {w n visible} (h : Grow.visible w n true = some visible) :
    visible.size = n * 8 ∧ visible.base = w.base ∧ visible.owner = none ∧
    visible.mutable = false ∧ visible.size ≤ w.size := by
  unfold Grow.visible Window.project at h
  split at h
  · rename_i fits
    cases h
    exact ⟨rfl,rfl,rfl,rfl,by simpa using fits.1⟩
  · contradiction

end Production.Standard.General.Resolved.Core.Spread
