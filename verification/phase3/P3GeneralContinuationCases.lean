import P3GeneralContinuation
import P3GeneralFoldCases

namespace Production.Standard.General.Source.Sequence.Fold.ContinuationTests
open PartC Staging.Publication Staging.Publication.Tests
set_option autoImplicit false

theorem noRelease (vs s) (w : Window) : ¬w.owns (snapshot vs s) := by
  rintro ⟨_,_,⟨_,_,ticket⟩,_⟩
  rw [(noAuthority vs s).1] at ticket
  contradiction

theorem noDiscardedCells (s) (r : Ref) (v : Value) :
    (r,v) ∉ (snapshot [] s).objects := by
  intro mem
  obtain ⟨p,a,edge,same⟩ := (snapshotCells.mp mem).1
  clear same
  induction edge with
  | root pos _ => simp at pos
  | child _ _ _ ih => exact ih

theorem noStaleCopy {vs s a v other}
    (current : s.objects.lookup a = some other) (replaced : other ≠ v) :
    (a,v) ∉ (snapshot vs s).objects :=
  fun stale => replaced (Option.some.inj (current.symm.trans (snapshotCells.mp stale).2))

theorem noUnrelatedCell {vs s a v}
    (privateCell : ∀ p ref, Safety.At (Authority.enter s vs) vs p ref → Production.origin ref ≠ a) :
    (a,v) ∉ (snapshot vs s).objects := by
  intro mem
  obtain ⟨p,b,seen,same⟩ := (snapshotCells.mp mem).1
  exact privateCell p b seen same

theorem bothFields :
    (first,payloadBits) ∈ (snapshot [image.value] host.shared).objects ∧
    (second,payloadBits) ∈ (snapshot [image.value] host.shared).objects := by
  constructor
  · exact snapshotCells.mpr ⟨⟨[0,0],first,.root (v := image.value) (off := 0) rfl rfl,rfl⟩,rfl⟩
  · exact snapshotCells.mpr ⟨⟨[0,1],second,.root (v := image.value) (off := 8) rfl rfl,rfl⟩,rfl⟩

theorem stillOwned :
    Deliver ⟨.forced false,false,("macos","aarch64")⟩ .backing
      (privateReply reply [image.value]) empty Staging.Publication.Tests.result (.value restored) :=
  snapshotResult backed rfl

theorem stillNested :
    Known (asInput ⟨.required,false⟩ false (snapshot [image.value] host.shared) image.value) ∧
    ¬ Known (asInput ⟨.required,false⟩ true (snapshot [image.value] host.shared) image.value) := by
  constructor
  · exact ⟨[image.value],[],rfl,rfl,snapshotClosed.mpr actual.contents⟩
  · exact missing (.inl (by simp [asInput,exposed]))

end Production.Standard.General.Source.Sequence.Fold.ContinuationTests
