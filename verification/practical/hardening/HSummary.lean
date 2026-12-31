import HStorage

namespace Practical.Hardening.Summary
open Practical.Hardening.Storage
set_option autoImplicit false

-- The shape is in result order. False denotes a scalar and true denotes
-- a whole, independent returned buffer. Ids are logical caller tickets.
abbrev Slots := List (Option Nat)

def outputs (n : Nat) : List Bool → Slots
  | [] => []
  | false::xs => none :: outputs n xs
  | true::xs => some n :: outputs (n+1) xs

def owners (xs : Slots) := xs.filterMap id

theorem layout (n : Nat) (xs : List Bool) :
    (outputs n xs).map Option.isSome = xs ∧
    owners (outputs n xs) = List.range' n (xs.count true) := by
  induction xs generalizing n with
  | nil => simp [outputs,owners]
  | cons b xs ih =>
    have plain := ih n
    have more := ih (n+1)
    unfold owners at *
    cases b <;> simp [outputs,plain.1,plain.2,more.1,more.2,List.range'_succ]

theorem consecutive (n : Nat) (left right : List Bool) :
    outputs n (left ++ right) =
      outputs n left ++ outputs (n + left.count true) right := by
  induction left generalizing n with
  | nil => simp [outputs]
  | cons b xs ih =>
    cases b <;> simp [outputs,ih,Nat.add_assoc,Nat.add_comm 1]

theorem independent (n : Nat) (xs : List Bool) :
    (owners (outputs n xs)).Nodup ∧ ∀ o ∈ owners (outputs n xs), n ≤ o := by
  rw [(layout n xs).2]
  refine ⟨List.nodup_range',?_⟩
  intro o h
  obtain ⟨i,_,rfl⟩ := List.mem_range'.mp h
  omega

-- Summaries may have a different physical allocation order. Check the
-- shape, freshness and disjointness directly, ignoring scalar contents.
def valid (n : Nat) (shape : List Bool) (slots : Slots) : Bool :=
  slots.map Option.isSome == shape && decide (owners slots).Nodup &&
    (owners slots).all (n ≤ ·)

theorem produced (n : Nat) (xs : List Bool) : valid n xs (outputs n xs) := by
  obtain ⟨distinct,lower⟩ := independent n xs
  simp [valid,(layout n xs).1,distinct,List.all_eq_true]
  exact lower

theorem notBorrowed {n shape slots o} (ok : valid n shape slots)
    (old : o < n) : some o ∉ slots := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  intro found
  have bound := ok.2 o (List.mem_filterMap.mpr ⟨some o,found,rfl⟩)
  omega

-- Debit all actions, not just the result the caller happens to keep.
def paid (slots : Slots) (released forwarded : List Nat) :=
  decide ((released ++ forwarded).Perm (owners slots))

theorem accounting (slots : Slots) (released forwarded : List Nat) :
    paid slots released forwarded ↔
      ∀ o, released.count o + forwarded.count o = (owners slots).count o := by
  simp [paid,List.perm_iff_count,List.count_append]

theorem custody {n shape slots released forwarded} (ok : valid n shape slots)
    (done : paid slots released forwarded) :
    (released ++ forwarded).Nodup ∧
    ∀ o, some o ∈ slots ↔ o ∈ released ∨ o ∈ forwarded := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have eq := of_decide_eq_true done
  refine ⟨eq.nodup_iff.mpr ok.1.2,?_⟩
  intro o
  rw [← List.mem_append,eq.mem_iff]
  simp [owners,List.mem_filterMap]

-- Moves issue fresh authority for the same allocation, unlike cloning.
structure Ledger where
  heap : State
  backing : Nat → Nat

def transfer (l : Ledger) (src dst : Nat) (success : Bool) : Ledger :=
  if success then
    let s := l.heap
    ⟨allocate (release s (s.slot src)) dst,
      fun t => if t = s.next then l.backing (s.slot src) else l.backing t⟩
  else l

theorem moved (l : Ledger) (ok : Valid l.heap) (src dst : Nat) :
    let post := transfer l src dst true
    Valid post.heap ∧ post.heap.live (post.heap.slot dst) ∧
    post.backing (post.heap.slot dst) = l.backing (l.heap.slot src) ∧
    (∀ i, i ≠ dst → post.heap.slot i = l.heap.slot i) ∧
    ∀ alias, l.heap.slot alias = l.heap.slot src →
      ∀ tail : List Action, (tail.foldl step post.heap).live (l.heap.slot alias) = false := by
  dsimp only
  refine ⟨fresh _ (retired _ ok _) _, by simp [transfer,allocate,Storage.bind,release],
    by simp [transfer,allocate,Storage.bind,release],?_,?_⟩
  · intro i ne
    simp [transfer,allocate,Storage.bind,release,ne]
  · intro i eq tail
    have lt := ok.1 src
    rw [eq]
    exact (noRevival _ _ (Nat.lt_succ_of_lt lt)
      (by simp [transfer,allocate,release,Nat.ne_of_lt lt]) tail).2

theorem conditional (l : Ledger) (ok : Valid l.heap) (src dst i : Nat)
    (alias : l.heap.slot i = l.heap.slot src) (alive : l.heap.live (l.heap.slot i))
    (success : Bool) :
    (transfer l src dst success).heap.live (l.heap.slot i) = !success := by
  cases success
  · exact alive
  · exact (moved l ok src dst).2.2.2.2 i alias []

-- A transition is not permission to perform it. Refuse calls with a stale
-- source even if the callee would have reported failure.
def attempt (l : Ledger) (src dst : Nat) (success : Bool) : Option Ledger :=
  if l.heap.live (l.heap.slot src) then some (transfer l src dst success) else none

def Unique (l : Ledger) : Prop :=
  ∀ i j, l.heap.live i → l.heap.live j → l.backing i = l.backing j → i = j

theorem permitted {l post : Ledger} {src dst : Nat} {success : Bool} :
    attempt l src dst success = some post ↔
      l.heap.live (l.heap.slot src) ∧ post = transfer l src dst success := by
  unfold attempt
  cases l.heap.live (l.heap.slot src) with
  | false => simp
  | true => simp only [ite_true,Option.some.injEq,true_and]; exact eq_comm

theorem exclusive {l post : Ledger} {src dst : Nat} {success : Bool}
    (before : Unique l) (run : attempt l src dst success = some post) : Unique post := by
  obtain ⟨live,rfl⟩ := permitted.mp run
  cases success
  · exact before
  intro i j hi hj same
  simp only [transfer,ite_true,allocate,release] at hi hj same
  by_cases a : i = l.heap.next <;> by_cases b : j = l.heap.next
  · exact a.trans b.symm
  · simp only [a,ite_true,b,ite_false] at same hj
    split at hj
    · contradiction
    · rename_i other
      exact False.elim (other (before _ _ live hj same).symm)
  · simp only [a,ite_false,b,ite_true] at same hi
    split at hi
    · contradiction
    · rename_i other
      exact False.elim (other (before _ _ hi live same))
  · simp only [a,b,ite_false] at same hi hj
    split at hi
    · contradiction
    split at hj
    · contradiction
    exact before i j hi hj same

end Practical.Hardening.Summary
