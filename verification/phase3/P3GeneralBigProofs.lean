import P3GeneralNumeric
import P3GeneralImportScope

namespace Production.Standard.General.Resolved.Core.Big
open PartC Control
set_option autoImplicit false

-- The length codec preserves each supported allocation extent.
theorem sizeCodec (n : Nat) (fits : n < 2^63) :
    (Pilot.decode (Pilot.encode (BitVec.ofNat 64 n))).toNat = n := by
  have r : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
  simp [Pilot.encode,Pilot.decode,r,BitVec.toNat_ofNat]
  omega

theorem ownHeader (r : Ref) (n : Nat) (base : r.offset = 0) (pos : 0 < n) (fits : n < 2^63) :
    backing (header ⟨r,n,true,some 0⟩) = some (some ⟨r,n,true,some 0⟩) := by
  have len : (Pilot.encode (BitVec.ofNat 64 n)).bits.length = 8 := rfl
  have bytes : (Pilot.decode {header ⟨r,n,true,some 0⟩ with
      bits := (header ⟨r,n,true,some 0⟩).bits.drop 8}).toNat = n := sizeCodec n fits
  unfold backing
  rw [bytes]
  simp [header,len,base,pos,fits,guard]

theorem emptyHeader : backing vacant = some none := by decide +kernel

theorem failedChange (p : Site) (slot : Window) (n : Int) :
    setFraction p slot n 0 true = values [.bigError true] ∧
    setFraction p slot n 0 false = trap p "zero denominator" := ⟨rfl,rfl⟩

theorem freshBeforeDrop (p : Site) (slot : Window) (v : Numbers.Number) (done : Code)
    (nz : v.asRat ≠ 0) (fits : (ThorFrontResolve.spelling v.display).length < 2^63) :
    replace p slot v done =
    .fresh fun n => .action (.allocate p n 0 ⟨v.kind.name,ThorFrontResolve.spelling v.display,[]⟩ fun w =>
      inspect p slot fun old =>
        let write : Code := .action (.store p slot 0 (header w) done)
        match old with
        | none => write
        | some current => .action (.release p current write)) := by
  simp [replace,retain,nz,fits]
  funext n
  congr 2


theorem zeroIsVacant (p : Site) (k : Numbers.Kind) (resume : Value → Code) :
    retain p (zero k) resume = resume vacant := by cases k <;> rfl

theorem nativeRange :
    WordType.fits ⟨false,128⟩ (2^128-1) ∧ ¬WordType.fits ⟨false,128⟩ (2^128) ∧
    ¬WordType.fits ⟨false,64⟩ (-1) ∧ WordType.fits ⟨true,64⟩ (-(2^63)) ∧
    ¬WordType.fits ⟨true,64⟩ (2^63) := by decide +kernel

theorem domain (p : Site) :
    parse p .rational "1__2/0".toList = values [.big (.fraction 0),.data (.flag false)] ∧
    parse p .rational "-2/0".toList = trap p "zero denominator" ∧
    parse p .rational "3e9223372036854775808".toList = trap p "exponent overflow" ∧
    parse p .rational "3e9223372036854775808x".toList =
      values [.big (.fraction 0),.data (.flag false)] := by exact ⟨rfl,rfl,rfl,rfl⟩

end Production.Standard.General.Resolved.Core.Big
