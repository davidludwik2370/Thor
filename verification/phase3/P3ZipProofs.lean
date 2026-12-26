import P3Zip

namespace Production.Standard.Calls.Zip
open PartC
set_option autoImplicit false

-- The constructor borrows a window even for a singleton input.
theorem borrow (w : Window) :
    w.project 0 w.size w.mutable = some {w with owner := none} := by
  simp [Window.project]

def count (n : Nat) := Datum.number (BitVec.ofNat 64 n)

theorem signed {n : Nat} (fits : n < 2^63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  change (OfNat.ofNat n : BitVec 64).toInt = _
  rw [BitVec.toInt_ofNat,Int.bmod_eq_of_le] <;> omega

theorem shorter {u v : Nat} (a : u < 2^63) (b : v < 2^63) :
    (if (BitVec.ofNat 64 v).slt (BitVec.ofNat 64 u) then BitVec.ofNat 64 v else
      BitVec.ofNat 64 u) = BitVec.ofNat 64 (min u v) := by
  rw [BitVec.slt_eq_decide,signed a,signed b]
  simp only [decide_eq_true_eq]
  split
  · rw [Nat.min_eq_right (by omega)]
  · rw [Nat.min_eq_left (by omega)]

-- The signed minimum instruction is correct for every nonempty
-- argument vector whose lengths can be represented by the target int.
theorem shortest (u : Nat) (xs : List Nat) (fits : ∀ n ∈ u::xs, n < 2^63) :
    reduceValues .minimum ((u::xs).map count) =
      some (count (xs.foldl min u)) := by
  induction xs generalizing u with
  | nil => rfl
  | cons v vs ih =>
    have a := fits u (by simp)
    have b := fits v (by simp)
    have tail := ih (min u v) (by
      intro n h
      rcases List.mem_cons.mp h with rfl|h
      · omega
      · exact fits _ (by simp [h]))
    simp [reduceValues,count,shorter a b] at tail ⊢
    exact tail

theorem limit (u : Nat) (xs : List Nat) (i : Nat) :
    i < xs.foldl min u ↔ ∀ n ∈ u::xs, i < n := by
  induction xs generalizing u with
  | nil => simp
  | cons v vs ih => simp [ih,Nat.lt_min,and_assoc]

-- The temporary range in select cannot increase the extent of a
-- column. The row points at the byte offset within the *original*
-- subview. Neither the column nor an element acquires release rights.
theorem truncate (w : Window) (n : Nat) (le : n ≤ w.size / 8) :
    checkedWindow true w (.range false true) [n] =
      some {w with size := n*8,owner := none} := by
  simp [checkedWindow,selectWindow,position,segment,Window.project,
    show ¬ (n : Int) < 0 by omega] <;> omega

theorem offset (w : Window) (i : Nat) (le : i < w.size / 8) :
    checkedWindow true w .item [i] = some
      ⟨{w.base with offset := w.base.offset + i*8},8,w.mutable,none⟩ := by
  simp [checkedWindow,selectWindow,position,segment,Window.project,
    show ¬ (i : Int) < 0 by omega] <;> omega

theorem row (w : Window) (n : Nat) (le : n ≤ w.size / 8) (i : Int) :
    ((checkedWindow true w (.range false true) [n]).bind fun v =>
      checkedWindow true v .item [i]).isSome ↔ 0 ≤ i ∧ i < n := by
  rw [truncate w n le]
  simp [nativeElement]

theorem locations (w : Window) (n i : Nat) (le : n ≤ w.size / 8) (valid : i < n) :
    ((checkedWindow true w (.range false true) [n]).bind fun v =>
      checkedWindow true v .item [i]) = checkedWindow true w .item [i] := by
  rw [truncate w n le,Option.bind_some,offset _ i (by simp [valid]),offset w i (by omega)]

end Production.Standard.Calls.Zip
