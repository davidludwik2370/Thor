import HCache
import ThorPrintSplice

namespace Practical.Hardening.Edit
open ThorPrintSplice (Patch plan)
open ThorPrintCuts (sorted cut)
open ThorInput (Bytes)
set_option autoImplicit false

-- The order is the reverse of application order, including any ties.
abbrev Batch := List (Patch Nat)

def asInput (x : Patch Nat) : ThorInput.Edit := ⟨x.1,x.2.1,x.2.2⟩

def replace (raw : Bytes) (x : Patch Nat) :=
  raw.take x.1 ++ x.2.2 ++ raw.drop x.2.1

def descending (raw : Bytes) (xs : Batch) := xs.reverse.foldl replace raw

theorem backwards (raw : Bytes) (xs : Batch) (c : Nat)
    (order : sorted c raw.length (plan xs)) :
    descending raw xs = raw.take c ++ ThorPrintSplice.applyEdits raw c xs := by
  induction xs generalizing c with
  | nil => simp [descending,ThorPrintSplice.applyEdits]
  | cons x xs ih =>
    obtain ⟨a,b,t⟩ := x
    obtain ⟨ca,ab,rest⟩ := order
    change sorted b raw.length (plan xs) at rest
    have size : (raw.take b).length = b := by
      simp [Nat.min_eq_left (ThorPrintSplice.limit rest)]
    have cutAt : raw.take a = raw.take c ++ (raw.drop c).take (a-c) := by
      rw [← List.take_add,Nat.add_sub_of_le ca]
    have first : descending raw ((a,b,t)::xs) = replace (descending raw xs) (a,b,t) := by
      simp [descending]
    rw [first,ih b rest]
    simp only [replace,List.take_append_of_le_length (show a ≤ (raw.take b).length by omega),
      List.take_take,Nat.min_eq_left ab,cutAt,ThorPrintSplice.applyEdits,List.append_assoc]
    rw [show b = (raw.take b).length from size.symm] -- use the saved prefix
    simp [size]

theorem forward (raw : Bytes) (xs : Batch) (c : Nat)
    (order : sorted c raw.length (plan xs)) :
    ThorInput.applyEdits (raw.drop c) c (xs.map asInput) =
    some (ThorPrintSplice.applyEdits raw c xs) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b,t⟩ := x
    obtain ⟨ca,ab,rest⟩ := order
    change sorted b raw.length (plan xs) at rest
    have bound := ThorPrintSplice.limit rest
    have eq : c + (b-c) = b := by omega
    simp [ThorInput.applyEdits,ThorPrintSplice.applyEdits,asInput,ca,ab,guard,
      show b ≤ raw.length - c + c by omega,List.drop_drop,eq,ih b rest]

theorem sameBytes (raw : Bytes) (xs : Batch) (order : sorted 0 raw.length (plan xs)) :
    ThorInput.applyEdits raw 0 (xs.map asInput) = some (descending raw xs) := by
  rw [backwards raw xs 0 order]
  simpa using forward raw xs 0 order

-- Sum signed byte changes, matching the remapper. A point uses the
-- opening rule at both ends. Ranges below are nonempty and untouched.
def shift (p : Nat) (opening : Bool) : List ThorPrintCuts.Edit → Int
  | [] => 0
  | (a,b,n)::xs =>
    (if b ≤ p ∧ (opening ∨ a < p) then (n : Int) - (b-a : Nat) else 0) +
    shift p opening xs

theorem later {c last p : Nat} {xs : List ThorPrintCuts.Edit}
    (order : sorted c last xs) (opening : Bool) (beyond : p ≤ c)
    (strict : opening → p < c) : shift p opening xs = 0 := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b,n⟩ := x
    obtain ⟨ca,ab,rest⟩ := order
    have skip : ¬(b ≤ p ∧ (opening ∨ a < p)) := by
      rintro ⟨bp,yes|lt⟩
      · have := strict yes; omega
      · omega
    simp [shift,skip,ih rest (by omega) (fun h => by have := strict h; omega)]

theorem offsets {xs : List ThorPrintCuts.Edit} {c p q last : Nat}
    (order : sorted c last xs) (start : c ≤ p) (width : p < q) (bound : q ≤ last)
    (apart : ∀ x ∈ xs, x.2.1 ≤ p ∨ q ≤ x.1) :
    (cut c 0 p true xs : Int) = (p : Int) - c + shift p true xs ∧
    (cut c 0 q false xs : Int) = (q : Int) - c + shift q false xs := by
  induction xs generalizing c with
  | nil => simp only [cut,shift]; omega
  | cons x xs ih =>
    obtain ⟨a,b,n⟩ := x
    obtain ⟨ca,ab,rest⟩ := order
    rcases apart (a,b,n) List.mem_cons_self with prior|next
    · change b ≤ p at prior
      obtain ⟨left,right⟩ := ThorPrintSplice.after (c:=c) (k:=n) (a:=a) width prior rest bound
      obtain ⟨lo,hi⟩ := ih rest prior (fun x h => apart x (List.mem_cons_of_mem _ h))
      rw [left,right,shift,shift]
      simp only [prior,show b ≤ q by omega, show a < q by omega,true_or,or_true,
        and_self,↓reduceIte]
      simp only [Int.natCast_add,Int.ofNat_sub ca,Int.ofNat_sub ab]
      omega
    · change q ≤ a at next
      obtain ⟨left,right⟩ := ThorPrintSplice.before (c:=c) (k:=n) xs width next ab
      rw [left,right,shift,shift,later rest true (by omega) (by omega),
          later rest false (by omega) (by simp)]
      simp only [Int.ofNat_sub start,Int.ofNat_sub (show c ≤ q by omega)]
      have no : ¬ b ≤ p := by omega
      have le : ¬ a < q := by omega
      simp [no,le]

theorem remapped {raw : Bytes} {xs : Batch} {p q : Nat}
    (order : sorted 0 raw.length (plan xs)) (width : p < q) (bound : q ≤ raw.length)
    (apart : ∀ e ∈ xs, e.2.1 ≤ p ∨ q ≤ e.1) :
    let left := (p : Int) + shift p true (plan xs)
    let right := (q : Int) + shift q false (plan xs)
    0 ≤ left ∧ right = left + (q-p : Nat) ∧
      ((descending raw xs).drop left.toNat).take (q-p) = (raw.drop p).take (q-p) := by
  have disjoint : ∀ x ∈ plan xs, x.2.1 ≤ p ∨ q ≤ x.1 := by
    intro x h
    obtain ⟨⟨a,b,t⟩,mem,rfl⟩ := List.mem_map.mp h
    exact apart _ mem
  obtain ⟨lo,hi⟩ := offsets order (Nat.zero_le _) width bound disjoint
  obtain ⟨len,same⟩ := ThorPrintSplice.retain order (Nat.zero_le _) width bound apart
  simp only [Int.natCast_zero,Int.sub_zero] at lo hi
  simp only [← lo,← hi,Int.toNat_natCast, backwards raw xs 0 order,List.take_zero,List.nil_append]
  exact ⟨by omega,by omega,same⟩

-- Rust computes deltas in discovery order before sorting for application.
theorem reorder {xs ys : List ThorPrintCuts.Edit} (perm : xs.Perm ys) (p side) :
    shift p side xs = shift p side ys := by
  induction perm with
  | nil => rfl
  | cons x _ ih => obtain ⟨_,_,_⟩ := x; simp only [shift,ih]
  | swap x y _ =>
    obtain ⟨_,_,_⟩ := x
    obtain ⟨_,_,_⟩ := y
    simp only [shift]; omega
  | trans _ _ ih ik => exact ih.trans ik

open ThorShipReads (World Query)

def overlay (w : World) (dir name : String) (bytes : Bytes) : World :=
  fun q => if q = .file dir name then some (.data bytes) else w q

def publish (w : World) (dir name : String) (old : Bytes) (xs : Batch) : Option World := do
  guard (w (.file dir name) == some (.data old))
  let result ← ThorInput.applyEdits old 0 (xs.map asInput)
  return overlay w dir name result

theorem current {w dir name old xs now} (done : publish w dir name old xs = some now)
    (order : sorted 0 old.length (plan xs)) :
    w (.file dir name) = some (.data old) ∧
    now (.file dir name) = some (.data (descending old xs)) ∧
    ∀ q, q ≠ .file dir name → now q = w q := by
  by_cases seen : w (.file dir name) = some (.data old)
  · simp [publish,sameBytes _ _ order,guard,seen] at done
    subst now
    exact ⟨seen,by simp [overlay],fun q diff => by simp [overlay,diff]⟩
  · simp [publish,guard,seen] at done
    contradiction

theorem stale {w : World} {dir name old} (xs : Batch)
    (moved : w (.file dir name) ≠ some (.data old)) : publish w dir name old xs = none := by
  simp [publish,guard,moved]

theorem invalidated {α : Type} {s : ThorShipStore.Store α} {i k x rs dir name old xs before now}
    (stored : s.lookup i = some (k,x,rs))
    (read : (Query.file dir name,ThorShipReads.Value.data old) ∈ rs)
    (done : publish before dir name old xs = some now)
    (order : sorted 0 old.length (plan xs)) (changed : descending old xs ≠ old) :
    ThorShipStore.probe s i k now = none := by
  have fresh := (current done order).2.1
  exact ThorShipStore.mismatch stored k now
    (.inr (ThorShipReads.invalid read (by simp [fresh,changed])))

end Practical.Hardening.Edit
