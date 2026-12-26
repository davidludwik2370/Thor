import P3GeneralSourceFiles

namespace Production.Standard.General.Reference.Surface.Selection
open PartC
open ThorFrontDiscovery (Entry)
open ThorC1ScanBoundary.Prologue (collectTags fold)
set_option autoImplicit false

-- When the older header reader also has a derivation, it observes the
-- same selection and package position. The new definition does not
-- depend on the old reader finding its source policy.
theorem agrees {cfg e u events tags}
    (kept : document cfg true e = some (some u))
    (seen : ThorC1ScanBoundary.Prologue.read cfg false e.raw = some (events,tags)) :
    choose cfg false e = some true ∧ u.original = e ∧ u.offset = tags.offset := by
  have h := seen
  unfold ThorC1ScanBoundary.Prologue.read at h
  rw [ThorC1ScanBoundary.Prologue.decoded] at h
  obtain ⟨_,decision,h⟩ := Option.bind_eq_some_iff.mp h
  cases decision
  obtain ⟨_,found,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,folded,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have offset := (ThorC1ScanBoundary.Prologue.kept folded).1
  unfold document at kept
  obtain ⟨_,_,kept⟩ := Option.bind_eq_some_iff.mp kept
  obtain ⟨_,_,kept⟩ := Option.bind_eq_some_iff.mp kept
  cases named : listedName cfg e <;> simp [eligible,named,found,folded] at kept
  split at kept
  · rename_i on
    obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp kept
    cases same
    exact ⟨by simp [choose,named,seen,on],rfl,offset.symm⟩
  · cases kept

end Production.Standard.General.Reference.Surface.Selection
