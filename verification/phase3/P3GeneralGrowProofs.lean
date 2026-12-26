import P3GeneralGrow
import P3GeneralBigProofs

namespace Production.Standard.General.Resolved.Core.Grow
open PartC Control
set_option autoImplicit false

theorem countWord (w : Window) (n : Nat) (fits : n < 2^63) :
    extent (header w n) 8 = n := Big.sizeCodec n fits

theorem capacityWord (w : Window) (n : Nat) (fits : w.size / 8 < 2^63) :
    extent (header w n) 16 = w.size / 8 := Big.sizeCodec _ fits

-- A copied header recovers the very same generation and authority.
theorem roundTrip {w : Window} {n : Nat} (h : valid w n) :
    readHeader (header w n) = some (w,n) := by
  obtain ⟨small, fits, aligned, origin⟩ := h
  by_cases z : w.size = 0
  · have zero : n = 0 := by omega
    rw [ite_eq_left z] at origin
    subst w n
    decide +kernel
  rw [ite_eq_right z] at origin
  have bytes : (header w n).bits.length = 40 := rfl
  have ar : w.size / 8 * 8 = w.size := by omega
  have bound : n ≤ w.size / 8 := by omega
  have nz : w.size / 8 ≠ 0 := by omega
  have refs : (header w n).references = [(0,w.base)] := by simp [header,z]
  unfold readHeader
  rw [countWord w n (by omega),capacityWord w n (by omega),bytes,refs]
  obtain ⟨base,mutableFlag,owner⟩ := origin
  cases w
  simp_all [guard]
  intro smaller
  omega

theorem targetEnough {capacity n added : Nat} {single : Bool}
    (bound : n ≤ capacity) (one : single → added = 1) :
    capacity ≤ target capacity n added single ∧
    n + added ≤ target capacity n added single ∧
    (target capacity n added single = capacity ↔ n + added ≤ capacity) := by
  unfold target
  split
  · omega
  split
  · rename_i s
    specialize one s
    omega
  omega

theorem spreadDistinction : target 1 1 1 true = 8 ∧ target 1 1 1 false = 10 := by
  decide +kernel

theorem retainBacking (p : Site) (w : Window) (capacity : Nat) (use : Window → Code)
    (fits : capacity ≤ w.size/8) : room p w capacity use = use w := by
  simp [room, show capacity*8 ≤ w.size by omega]

theorem shrinkOnly (p : Site) (slot w : Window) (n count : Nat)
    (small : count ≤ n) (fits : n*8 ≤ w.size) :
    resize p slot w n count = save p slot w count skip := by
  have noBytes : min count (w.size/8)-n = 0 := by omega
  unfold resize
  rw [noBytes,retainBacking _ _ _ _ (by omega)]
  rfl

theorem noElements (p : Site) (slot w : Window) (n : Nat) (capture : (Value → Code) → Code) :
    append p slot w n 0 false capture = number 0 := rfl

theorem releasedOnMove {h : Heap} (good : Fresh h) {w aliasView : Window}
    {n : Nat} {lock : Bool} (borrow : visible w n lock = some aliasView)
    (owned : live h.shared w.base) (slot ticket v) :
    aliasView.owner = none ∧
    ¬live (replaceBlock h w.base slot ticket v).2.shared aliasView.base := by
  obtain ⟨same,unowned,_⟩ := cannotAmplify borrow
  exact ⟨unowned,revokeAllViews good owned ⟨same.1.symm,same.2.symm⟩ slot ticket v⟩

end Production.Standard.General.Resolved.Core.Grow
