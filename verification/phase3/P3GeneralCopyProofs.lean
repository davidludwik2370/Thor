import P3GeneralSequence

namespace Production.Standard.General.Resolved.Core.Sequence
open PartC Control
set_option autoImplicit false

theorem bothBounds (dst src : Window) (stride : Nat) :
    count stride dst src * stride ≤ dst.size ∧
    count stride dst src * stride ≤ src.size := by
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_right stride (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
  · exact Nat.le_trans (Nat.mul_le_mul_right stride (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)

theorem emptyMove (p : Site) (stride : Nat) (dst src : Window) (done : Nat → Code)
    (empty : count stride dst src = 0) : move p stride dst src done = done 0 := by
  simp [move,empty]

theorem snapshotFirst (p : Site) (stride : Nat) (dst src : Window) (done : Nat → Code)
    (nonempty : count stride dst src ≠ 0) :
    move p stride dst src done =
      .action (.load p src 0 (count stride dst src * stride) "slice-data" fun image =>
        .action (.store p dst 0 image (done (count stride dst src)))) := by
  simp [move,nonempty]

-- The old source contributes all bytes of the destination interval.
-- Suffixes of the original destination are indexed at the same offset.
theorem intervals (dst src : Value) (di si n : Nat)
    (fitsSrc : si + n ≤ src.bits.length) (fitsDst : di + n ≤ dst.bits.length) :
    let image := bytesAt 8 src si n "slice-data"
    let out := Production.overwrite 8 dst di image
    out.bits.take di = dst.bits.take di ∧
    (out.bits.drop di).take n = (src.bits.drop si).take n ∧
    out.bits.drop (di+n) = dst.bits.drop (di+n) ∧
    out.bits.length = dst.bits.length := by
  let image := bytesAt 8 src si n "slice-data"
  have hleft : (dst.bits.take di).length = di := by rw [List.length_take]; omega
  have hmid : image.bits.length = n := by
    simp only [image,bytesAt,List.length_take,List.length_drop]
    omega
  refine ⟨?_,?_,?_,overwriteSize 8 dst image di (by rw [hmid]; exact fitsDst)⟩
  · simp only [Production.overwrite,List.append_assoc]
    exact List.take_left' hleft
  · simp only [Production.overwrite,List.append_assoc,List.drop_left' hleft]
    exact List.take_left' hmid
  · have h : (dst.bits.take di ++ image.bits).length = di+n := by
      rw [List.length_append,hleft,hmid]
    change ((dst.bits.take di ++ image.bits ++ dst.bits.drop (di+image.bits.length)).drop (di+n)) = _
    rw [List.drop_left' h,hmid]

-- No relative ordering or disjointness premise. This also covers self-copy.
theorem overlap (old : Value) (di si n : Nat)
    (fitsSrc : si+n ≤ old.bits.length) (fitsDst : di+n ≤ old.bits.length) :
    let out := Production.overwrite 8 old di (bytesAt 8 old si n "slice-data")
    (out.bits.drop di).take n = (old.bits.drop si).take n :=
  (intervals old old di si n fitsSrc fitsDst).2.1

-- Zero-sized make and clone return nil without consuming a fresh slot.
-- A zero-sized subview of live storage still has its real address.
theorem zeroBytes (p : Site) (use : Window → Code) :
    freshView p 0 use = use ⟨⟨0,0,0⟩,0,true,none⟩ := rfl

theorem emptyClone (p : Site) (src : Window) (empty : src.size = 0) :
    clone p src = values [.data (.view ⟨⟨0,0,0⟩,0,true,none⟩)] := by
  rw [clone,empty,zeroBytes,emptyMove]
  rfl

theorem badLength (p : Site) (n : Int) (neg : n < 0) :
    make p n = trap p "Invalid slice length for make" := by
  simp [make,neg]

theorem makeZero (p : Site) :
    make p 0 = values [.data (.view ⟨⟨0,0,0⟩,0,true,none⟩)] := rfl

theorem makeSize (p : Site) (n : Int) (positive : 0 < n) (fits : n * 8 < 2^63) :
    make p n = .fresh fun slot =>
      .action (.allocate p slot 0 ⟨"int-array",List.replicate (n.toNat * 8) 0,[]⟩
        fun w => values [.data (.view w)]) := by
  have nonzero : n.toNat * 8 ≠ 0 := by omega
  rw [make,ite_eq_right (by omega),ite_eq_left fits,freshView,ite_eq_right (by simpa using nonzero)]

theorem noWrappedSize (p : Site) (n : Int) (large : 2^63 ≤ n * 8) :
    make p n = .action (.opaque p none (malformed "slice byte count exceeds the allocation profile")) := by
  rw [make,ite_eq_right (by omega),ite_eq_right (by omega)]

end Production.Standard.General.Resolved.Core.Sequence
