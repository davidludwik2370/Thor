import P3GeneralTextHeaderProofs
import P3GeneralKeyCases

namespace Production.Standard.General.Resolved.Core
open PartC Control Calls.Gather
set_option autoImplicit false

-- A mutable local can forward the original release ticket, but it
-- cannot turn a borrowed or interior window into an owner. Reading a
-- field instead always produces a view, even in a mutable record.
theorem headerCopies (slot w : Window) (fits : w.size < 2^63) :
    (Rights.encode (.textOwner w)).bind (Rights.read (.info .text)) =
      some (.textOwner (imageView w)) ∧
    (Rights.encode (.textOwner w)).bind (Rights.localString slot) =
      some (.textOwner (if Rights.granted slot && Rights.granted w
        then {imageView w with mutable := true, owner := some 0}
        else imageView w)) := by
  let raw : Value := ⟨"string",List.replicate 8 0 ++
    (Pilot.encode (BitVec.ofNat 64 w.size)).bits,[(0,w.base)]⟩
  have enc : Calls.encode (.textOwner w) = some raw := by
    simp [Calls.encode,guard,fits,raw]
  have round := Text.headerRoundtrip w fits
  rw [enc,Option.bind_some] at round
  obtain ⟨strip,tag⟩ := Rights.unmark w raw rfl
  have read : Rights.read (.info .text) (Rights.mark w raw) =
      some (.textOwner (imageView w)) := by
    simp only [Rights.read,strip,round]
  simp only [Rights.encode,enc,Option.map_some,Option.bind_some,read]
  refine ⟨trivial,?_⟩
  cases h : Rights.granted slot <;>
    simp [Rights.localString,read,h,Rights.permission,tag]

-- No alternate ticket could ever be used to clean up a header
-- extracted from this slot. In particular two distinct local slots
-- cannot give the same payload two independent generations.
theorem headerTicket {slot w v : Window} {heap : Shared} (fits : w.size < 2^63)
    (copied : (Rights.encode (.textOwner w)).bind (Rights.localString slot) =
      some (.textOwner v)) (live : v.owns heap) :
    Rights.granted slot ∧ Rights.granted w ∧ v = w ∧
      heap.owners.lookup w.base = some 0 := by
  rw [(headerCopies slot w fits).2] at copied
  split at copied
  · rename_i both
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    have orig := b
    simp only [Rights.granted,Bool.and_eq_true,beq_iff_eq] at orig
    obtain ⟨⟨writable,_⟩,owner⟩ := orig
    have same : v = w := by
      cases w
      simp_all [imageView]
    subst v
    obtain ⟨_,_,⟨t,ok,has⟩,_⟩ := live
    rw [owner] at ok
    exact ⟨a,b,rfl,by simpa [Option.some.inj ok] using has⟩
  · have eq : v = imageView w := by simpa [eq_comm] using copied
    subst v
    obtain ⟨_,_,⟨t,ok,_⟩,_⟩ := live
    contradiction

-- Ending a local's scope is not a second delete of its payload.
theorem headerEnd (p : Site) (slot : Window) :
    primitive p .release [.cell (.info .text) slot] =
      .action (.load p slot 0 slot.size "string" (Rights.dispose p (.info .text))) ∧
    primitive p .retire [.cell (.info .text) slot] =
      .action (.release p slot skip) := ⟨rfl,rfl⟩

theorem setImageResult {items rows} (hit : items.mapM (tableRow .keys) = some rows) :
    let entries := appendRows (some .keys) [] rows
    storageImage (some .keys) items = some (image (some .keys) entries) ∧
    entries.Pairwise (fun a b => a.1 ≠ b.1) ∧
    ∀ k, entries.lookup k = latest k none rows := by
  refine ⟨by simp [storageImage,hit],noDuplicates rfl (by simp) _,?_⟩
  exact lookupLast rfl [] rows

end Production.Standard.General.Resolved.Core

namespace Production.Standard.General.Reference.Surface
open PartC
set_option autoImplicit false

theorem separateTemps (p q : Site) (i j : Nat) :
    resultKey p i "result" ≠ resultKey q j "temporary" := by
  simp [resultKey]

-- Projecting out an arbitrary prefix of blanks and retained values
-- does not change positions or ordering in the rest of the result.
theorem projectAppend {α : Type} (xs ys : List α) (bits tail : List Bool)
    (width : xs.length = bits.length) :
    keep (xs ++ ys) (bits ++ tail) = keep xs bits ++ keep ys tail := by
  induction xs generalizing bits with
  | nil => cases bits <;> simp_all [keep]
  | cons x xs ih =>
    cases bits with
    | nil => simp at width
    | cons b bs =>
      simp at width
      have rest := ih bs width
      cases b <;> simp [keep] at rest ⊢ <;> exact rest

end Production.Standard.General.Reference.Surface
