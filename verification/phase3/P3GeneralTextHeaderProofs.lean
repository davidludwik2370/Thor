import P3GeneralBigProofs
import P3GeneralStaticBacking

namespace Production.Standard.General.Resolved.Core.Text
open PartC Control
set_option autoImplicit false

-- Every representable count, offset and generation survives, with
-- either permission on the original and any release ticket.
theorem headerRoundtrip (w : Window) (fits : w.size < 2^63) :
    (Calls.encode (.textOwner w)).bind readHeader =
      some (.textOwner (imageView w)) := by
  let raw : Value := ⟨"string",List.replicate 8 0 ++
    (Pilot.encode (BitVec.ofNat 64 w.size)).bits,[(0,w.base)]⟩
  have enc : Calls.encode (.textOwner w) = some raw := by
    simp [Calls.encode,guard,fits,raw]
  have count : (Pilot.decode {raw with bits := raw.bits.drop 8}).toNat = w.size :=
    Big.sizeCodec _ fits
  have different : raw ≠ vacant := by simp [raw,vacant]
  rw [enc,Option.bind_some,readHeader,ite_eq_right different]
  simp only [count]
  simp [raw,imageView,Calls.encode,fits,guard]

theorem headerAuthority (w : Window) (fits : w.size < 2^63)
    {v : Window} (hit : (Calls.encode (.textOwner w)).bind readHeader = some (.textOwner v)) :
    v.base = w.base ∧ v.size = w.size ∧ v.mutable = false ∧ v.owner = none ∧
      ∀ heap, ¬ v.owns heap := by
  rw [headerRoundtrip w fits] at hit
  have h : v = imageView w := by simpa [eq_comm] using hit
  subst v
  exact ⟨rfl,rfl,rfl,rfl,fun heap => noStaticOwner w heap⟩

-- Successful decoding admits only nil or an exactly reconstructible
-- native header, regardless of which store supplied its bytes.
theorem canonical {raw : Value} {d : Calls.Datum} (ok : readHeader raw = some d) :
    (raw = vacant ∧ d = Calls.textChunk []) ∨
    (∃ r n, d = .textOwner ⟨r,n,false,none⟩ ∧ Calls.encode d = some raw) := by
  unfold readHeader at ok
  split at ok
  · exact .inl ⟨by assumption,by simpa using ok.symm⟩
  · split at ok
    · obtain ⟨_,h,e⟩ := Option.bind_eq_some_iff.mp ok
      simp [guard,failure] at h
      simp at e
      subst d
      exact .inr ⟨_,_,rfl,h⟩
    · contradiction

theorem sameImage (p q : Site) (v w : Value) :
    key p v = key q w ↔ p = q ∧ v = w := by simp [key]

theorem staticBytes (p : Site) (bs : ThorInput.Bytes) (valid : bs.all (· < 256))
    (nonempty : bs ≠ []) (next : Calls.Datum → Code) :
    let raw : Value := ⟨"string",bs,[]⟩
    prepare p (.info .text) (Calls.textChunk bs) next =
      .readOnly (key p raw) raw (fun w => next (.textOwner w)) := by
  simp [prepare,Calls.textChunk,valid,nonempty]

theorem dynamicBytes (p : Site) (w : Window) (next : Calls.Datum → Code) :
    prepare p (.info .text) (.textOwner w) next = next (.textOwner w) := rfl

theorem zeroStrings (p : Site) (next : Calls.Datum → Code) :
    prepare p (.info .text) (Calls.textChunk []) next = next (.record vacant) ∧
    readHeader vacant = some (Calls.textChunk []) := ⟨rfl,rfl⟩

theorem damagedHeaders :
    [⟨"string",List.replicate 8 0 ++ (Pilot.encode 9).bits,[]⟩,
     ⟨"string",List.replicate 16 0,[(1,⟨1,1,0⟩)]⟩,
     ⟨"string",List.replicate 16 0,[(0,⟨1,1,0⟩),(0,⟨2,1,0⟩)]⟩,
     ⟨"string",List.replicate 15 0,[(0,⟨1,1,0⟩)]⟩,
     ⟨"string",List.replicate 8 0 ++ (Pilot.encode (2^63)).bits,[(0,⟨2,1,0⟩)]⟩,
     ⟨"[]int",List.replicate 16 0,[(0,⟨1,1,0⟩)]⟩].all
      (fun v => (readHeader v).isNone) := by decide +kernel

end Production.Standard.General.Resolved.Core.Text
