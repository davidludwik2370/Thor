import P3GeneralSequence
import P3SeriesProofs
import P3GeneralService

namespace Production.Standard.General.Resolved.Core.Sequence
open PartC Control
set_option autoImplicit false

-- A default integer comparison cannot observe the work array. Its
-- permutation contains all duplicates, in the signed order.
theorem signedOrder (xs : List (BitVec 64)) :
    Services.orderedCopy Calls.Series.signedLess xs (Calls.Series.sortedCopy xs) :=
  ⟨(Calls.Series.ordered xs).1, (Calls.Series.sorted xs).2.2⟩

theorem snapshotSize (xs : List (BitVec 64)) :
    (Calls.Series.image xs).bits.length = xs.length * 8 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Calls.Series.image (x :: xs)).bits.length = _
    have size : (Pilot.encode x).bits.length = 8 := rfl
    simp only [Calls.Series.image,List.flatMap_cons,List.length_append,size,List.length_cons] at *
    omega

theorem sortedExtent (xs : List (BitVec 64)) :
    (Calls.Series.image (Calls.Series.sortedCopy xs)).bits.length = xs.length * 8 := by
  rw [snapshotSize, Services.permutation (signedOrder xs)]

-- Decode the actual byte image of a copy. The sign bit belongs to
-- the word, so this includes the minimum signed value.
theorem wordCodec (x : BitVec 64) : Pilot.decode (Pilot.encode x) = x := by
  have r : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
  apply BitVec.eq_of_toNat_eq
  have fit := x.isLt
  simp [Pilot.encode,Pilot.decode,r,BitVec.toNat_ofNat]
  omega

theorem unpacked (xs : List (BitVec 64)) :
    Fixed.unpack (Calls.Series.image xs).bits =
      xs.map (fun x => .data (.number x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Fixed.unpack,snapshotSize,List.length_cons,Nat.mul_div_cancel _ (by decide : 0 < 8),
      List.range_succ_eq_map,List.map_cons,List.map_cons]
    have len : (Pilot.encode x).bits.length = 8 := rfl
    have bits : (Calls.Series.image (x::xs)).bits =
        (Pilot.encode x).bits ++ (Calls.Series.image xs).bits := rfl
    congr 1
    · rw [bits]
      simp only [Nat.mul_zero,List.drop_zero,List.take_append_of_le_length (show 8 ≤ (Pilot.encode x).bits.length by omega)]
      change Item.data (.number (Pilot.decode (Pilot.encode x))) = _
      rw [wordCodec]
    · rw [← ih,Fixed.unpack,snapshotSize,Nat.mul_div_cancel _ (by decide : 0 < 8),List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply,bits,Nat.mul_succ]
      rw [Nat.add_comm (8*i) 8,← List.drop_drop,List.drop_left' len]

theorem emptySort (p : Site) (src : Window) (empty : src.size = 0) :
    sorted p src = values [.data (.view ⟨⟨0,0,0⟩,0,true,none⟩)] := by
  simp [sorted,freshView,empty]

-- Both the success port and the partial value on failure must fit
-- a signed word. In particular, never truncate the overflowing digit.
theorem boundedPrefix (radix sign : Int) (bytes : List Nat)
    (n : Int) (seen : Bool) (fit : inRange n) :
    inRange (readDigits radix sign bytes n seen).1 := by
  induction bytes generalizing n seen with
  | nil => exact fit
  | cons c cs ih =>
    by_cases sep : c = 95
    · subst c
      exact ih n seen fit
    · rw [readDigits]
      · split
        · dsimp only
          split
          · rename_i valid
            exact ih _ true (Bool.and_eq_true_iff.mp valid).2
          · exact fit
        · exact fit
      · exact sep

-- Once prefix reading has a digit, continuation depends only on
-- the running total. Failure is absorbing even for a valid suffix.
theorem extendPrefix (radix sign : Int) (xs ys : List Nat) (n : Int) (seen : Bool) :
    readDigits radix sign (xs ++ ys) n seen =
      let (v,ok) := readDigits radix sign xs n seen
      if ok || !(seen || xs.any (· != 95)) then readDigits radix sign ys v ok
      else (v,false) := by
  induction xs generalizing n seen with
  | nil => cases seen <;> simp [readDigits]
  | cons c cs ih =>
    by_cases sep : c = 95
    · subst c
      simpa only [List.cons_append,readDigits,List.any_cons, bne_self_eq_false, Bool.false_or]
        using ih n seen
    · simp only [List.cons_append,readDigits,List.any_cons,show (c != 95) = true by simp [sep],Bool.true_or,
          Bool.or_true,Bool.not_true,Bool.or_false]
      cases h : Exact.digit (Char.ofNat c) with
      | none => rfl
      | some d =>
        simp only
        split
        · simpa using ih (n * radix + sign * d) true
        · rfl

theorem firstOverflow (radix sign n : Int) (c digit : Nat) (rest : List Nat) (seen : Bool)
    (sep : c ≠ 95) (found : Exact.digit (Char.ofNat c) = some digit)
    (large : inRange (n * radix + sign * digit) = false) :
    readDigits radix sign (c::rest) n seen = (n,false) := by
  rw [readDigits]
  · simp [found,large]
  · exact sep

theorem signedResult (bytes : ThorInput.Bytes) (radix : Int) :
    inRange (parseSigned bytes radix).1 := by
  unfold parseSigned
  dsimp only
  exact boundedPrefix _ _ _ 0 false (by decide)

end Production.Standard.General.Resolved.Core.Sequence
