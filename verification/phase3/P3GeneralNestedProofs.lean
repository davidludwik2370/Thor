import P3GeneralNested
import P3GeneralBigProofs

namespace Production.Standard.General.Resolved.Core.Nested
open PartC Control
set_option autoImplicit false

theorem elementIdentity (level : Nat) (w : Window) :
    part level (item level w) = some w := by
  cases level <;> simp [part,item]

-- Both the one-element case and every subrange are subwindows of
-- the captured outer backing. A cut cannot acquire a release ticket.
theorem selection {native w form indices v}
    (hit : select native w form indices = some v) :
    sameAllocation v.base w.base ∧ v.owner = none ∧ (v.mutable → w.mutable) ∧
    w.base.offset ≤ v.base.offset ∧ v.base.offset + v.size ≤ w.base.offset + w.size := by
  unfold select at hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,project⟩ := Option.bind_eq_some_iff.mp rest
  exact cannotAmplify project

private theorem byteWord (n : Nat) : (Grow.word n).all (· < 256) = true := by
  rw [List.all_eq_true]
  intro i member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
  exact decide_eq_true (Nat.mod_lt _ (by decide))

private def image (w : Window) (n : Nat) : Value :=
  Rights.mark w ⟨"slice-header",List.replicate 8 0 ++ Grow.word n,[(0,w.base)]⟩

set_option maxHeartbeats 1200000 in
private theorem imageSpec (w : Window) (n : Nat) (fits : n < 2^63) :
    (image w n).bits.length = 16 ∧ (image w n).bits.all (· < 256) = true ∧
    (Rights.strip (image w n)).bits.take 8 = List.replicate 8 0 ∧
    (image w n).references = [(0,w.base)] ∧
    Rights.marked (image w n) = Rights.granted w ∧
    Grow.extent (image w n) 8 = n := by
  have ok := byteWord n
  have z : List.replicate 8 (0 : Nat) = [0,0,0,0,0,0,0,0] := rfl
  by_cases h : Rights.granted w
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals simp only [image,Rights.mark,ite_eq_left h]
    · rfl
    · simp [z,ok]
    · rfl
    · simp [Rights.marked,h,z]
    · exact Big.sizeCodec n fits
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals simp only [image,Rights.mark,ite_eq_right h]
    · rfl
    · simp [z,ok]
    · rfl
    · simp [Rights.marked,h,z]
    · exact Big.sizeCodec n fits

-- All ranks, including empty non-nil subranges and whole-extent
-- borrows. A copied mutable header can only relay the existing ticket.
theorem roundTrip {level : Nat} {w : Window} (mutable : Bool)
    (aligned : w.size % stride level = 0) (fits : w.size < 2^63)
    (write : w.mutable) (ticket : w.owner = none ∨ (w.owner = some 0 ∧ w.base.offset = 0)) :
    (encode level w).bind (decode level mutable) =
      some (if mutable then w else Fixed.protect w) := by
  by_cases nil : w = Grow.nil
  · subst w
    cases level with
    | zero => cases mutable <;> decide +kernel
    | succ m =>
      change (encode 1 Grow.nil).bind (decode 1 mutable) =
        some (if mutable then Grow.nil else Fixed.protect Grow.nil)
      cases mutable <;> decide +kernel
  let n := w.size / stride level
  have extent : n * stride level = w.size := by
    rw [show n = w.size / stride level from rfl, Nat.mul_comm]
    have h := Nat.mod_add_div w.size (stride level)
    simpa only [aligned,Nat.zero_add] using h
  have small : n < 2^63 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fits
  have code : encode level w = some (image w n) := by
    simp [encode,aligned,fits,guard,nil,image,n]
  obtain ⟨len,bytes,zero,refs,marked,count⟩ := imageSpec w n small
  rw [code,Option.bind_some]
  unfold decode
  rcases ticket with none | ⟨own,offset⟩
  · have grant : Rights.granted w = false := by simp [Rights.granted,none]
    simp [len,bytes,zero,refs,marked,count,extent,fits,guard,grant,Rights.permission]
    cases w
    simp_all
  · have grant : Rights.granted w = true := by simp [Rights.granted,write,own,offset]
    simp [len,bytes,zero,refs,marked,count,extent,fits,guard,grant,offset,Rights.permission]
    cases w
    simp_all

end Production.Standard.General.Resolved.Core.Nested
