import HProjection

namespace Practical.Hardening.Growth
open Practical.Hardening Practical.Hardening.Projection
set_option autoImplicit false

-- 'slot' is the currently writable whole buffer header, not an old
-- copied header. The length and capacity are counts of elements.
structure Buffer where
  heap : Heap
  slot : Nat
  len : Nat
  cap : Nat

def head (b : Buffer) : View := ⟨b.heap.state.slot b.slot,0,b.len⟩

def Ready (b : Buffer) :=
  Valid b.heap ∧ b.heap.state.live (head b).gen ∧ b.len ≤ b.cap

inductive Request where
  | reserve (capacity : Nat)
  | resize (length : Nat)
  | append (item : Option View)

inductive Choice where
  | fail
  | stay
  | move
  deriving DecidableEq

def need (b : Buffer) : Request → Nat
  | .append _ => b.len+1
  | .resize n | .reserve n => n

def wants (b : Buffer) : Request → Nat
  | .append _ => b.len+1
  | .resize n => n
  | .reserve _ => b.len

def capacity (b : Buffer) : Request → Nat
  | .append _ => max (2*b.cap) 8
  | .resize n | .reserve n => n

-- The allocator is consulted only when the request exceeds capacity.
def outcome (b : Buffer) (r : Request) (c : Choice) :=
  if need b r ≤ b.cap then Choice.stay else c

def contents (b : Buffer) (r : Request) (actual : Choice) (j : Nat) : Option View :=
  let old := b.heap.cell (head b).gen j
  match r with
  | .reserve _ => old
  | .append v => if actual ≠ .fail ∧ j = b.len then v else old
  -- Reusable cells are cleared before the allocation attempt, even
  -- on failure. A shrink alone does not clear a saved slice's tail.
  | .resize n => if b.len ≤ j ∧ j < n ∧ (j < b.cap ∨ actual ≠ .fail) then none else old

def grow (b : Buffer) (r : Request) (c : Choice) : Buffer :=
  let actual := outcome b r c
  let t := Storage.step b.heap.state (.grow b.slot (decide (actual = .move)))
  let cells := fun g i =>
    if g = t.slot b.slot then contents b r actual i else b.heap.cell g i
  ⟨⟨t,cells⟩, b.slot, if actual = .fail then b.len else wants b r,
    if actual = .fail ∨ need b r ≤ b.cap then b.cap else capacity b r⟩

def Formed (b : Buffer) : Request → Prop
  | .append (some v) => v.gen < b.heap.state.next
  | _ => True

theorem within {b r} (fits : need b r ≤ b.cap) (c : Choice) :
    (grow b r c).heap.state = b.heap.state ∧
    (grow b r c).len = wants b r ∧ (grow b r c).cap = b.cap := by
  simp [grow,outcome,fits,Storage.step]

theorem failed {b r} (large : b.cap < need b r) :
    (grow b r .fail).heap.state = b.heap.state ∧
    head (grow b r .fail) = head b ∧ (grow b r .fail).cap = b.cap := by
  simp [head,grow,outcome,Nat.not_le.mpr large,Storage.step]

theorem owner (b : Buffer) (r : Request) (c : Choice) :
    (head (grow b r c)).gen =
      if outcome b r c = .move then b.heap.state.next else (head b).gen := by
  by_cases h : outcome b r c = .move <;>
    simp [head,grow,h,Storage.step,Storage.allocate,Storage.release,Storage.bind]

theorem indexed (b : Buffer) (r : Request) (c : Choice) (i : Nat) :
    (grow b r c).heap.cell (head (grow b r c)).gen i = contents b r (outcome b r c) i := by
  simp [grow,head]

theorem prefixKept (b : Buffer) (r : Request) (c : Choice) {i : Nat} (lt : i < b.len) :
    (grow b r c).heap.cell (head (grow b r c)).gen i = b.heap.cell (head b).gen i := by
  rw [indexed]
  cases r <;> simp [contents,Nat.not_le.mpr lt,Nat.ne_of_lt lt]

theorem appendAtEnd (b : Buffer) (v : Option View) (c : Choice) :
    let t := grow b (.append v) c
    t.heap.cell (head t).gen b.len =
      if outcome b (.append v) c = .fail then b.heap.cell (head b).gen b.len else v := by
  dsimp only
  rw [indexed]
  simp [contents]

theorem cleared {b : Buffer} {n i} (c : Choice) (fromLen : b.len ≤ i) (before : i < n)
    (exposed : i < b.cap ∨ outcome b (.resize n) c ≠ .fail) :
    let t := grow b (.resize n) c
    t.heap.cell (head t).gen i = none := by
  dsimp only
  rw [indexed]
  simp [contents,fromLen,before,exposed]

theorem shrink {b : Buffer} {n} (le : n ≤ b.len) (ok : Ready b) (c : Choice) :
    (grow b (.resize n) c).heap = b.heap := by
  have fits := Nat.le_trans le ok.2.2
  have same : contents b (.resize n) .stay = b.heap.cell (head b).gen := by
    funext i
    simp [contents]
    intro x y; omega
  have cell : (grow b (.resize n) c).heap.cell = b.heap.cell := by
    funext g i
    simp [grow,outcome,need,fits,same,Storage.step,head]
    intro eq; rw [eq]
  have ext (s t : Heap) (a : s.state = t.state) (b : s.cell = t.cell) : s = t := by
    cases s; cases t; simp_all
  exact ext _ _ (within (r:=.resize n) fits c).1 cell

theorem resized {b r c} (ok : Ready b) (formed : Formed b r) : Ready (grow b r c) := by
  have base := ok.1.1
  have next : b.heap.state.next ≤ (grow b r c).heap.state.next := by
    by_cases eq : outcome b r c = .move <;>
      simp [grow,eq,Storage.step,Storage.allocate,Storage.release]
  have old : ∀ g i v, b.heap.cell g i = some v → v.gen < (grow b r c).heap.state.next :=
    fun g i v eq => Nat.lt_of_lt_of_le (ok.1.2 g i v eq) next
  refine ⟨⟨Storage.preserved _ base _,?_⟩,?_,?_⟩
  · intro g i v eq
    by_cases hit : g = (head (grow b r c)).gen
    · subst g
      rw [indexed] at eq
      cases r with
      | append item =>
        simp only [contents] at eq
        split at eq
        · subst item; exact Nat.lt_of_lt_of_le formed next
        · exact old _ _ _ eq
      | resize n =>
        simp only [contents] at eq
        split at eq
        · contradiction
        · exact old _ _ _ eq
      | reserve n => exact old _ _ _ eq
    · have same : (grow b r c).heap.cell g i = b.heap.cell g i := ite_eq_right hit
      exact old g i v (same.symm.trans eq)
  · rw [owner]
    by_cases eq : outcome b r c = .move
    · simp [grow,eq,Storage.step,Storage.allocate,Storage.release]
    · simpa [grow,eq,Storage.step] using ok.2.1
  · have le := ok.2.2
    simp only [grow]
    by_cases fail : outcome b r c = .fail
    · simpa [fail]
    · simp [fail]
      split <;> cases r <;> simp [need,wants,capacity] at * <;> omega

theorem savedAlias {b r c} (ok : Ready b) (v : View) (same : v.gen = (head b).gen) :
    (grow b r c).heap.state.live v.gen ↔ outcome b r c ≠ .move := by
  have ne := Nat.ne_of_lt (ok.1.1.1 b.slot)
  rw [same]
  by_cases eq : outcome b r c = .move
  · simp [head,grow,eq,Storage.step,Storage.allocate,Storage.release,ne]
  · simpa [grow,eq,Storage.step] using ok.2.1

theorem staleForever {b r c} (ok : Ready b) (moved : outcome b r c = .move)
    (v : View) (same : v.gen = (head b).gen) (ops : List Storage.Action) :
    (ops.foldl Storage.step (grow b r c).heap.state).live v.gen = false := by
  have dead : (grow b r c).heap.state.live v.gen ≠ true :=
    fun live => (savedAlias ok v same).mp live moved
  have old : v.gen < b.heap.state.next := by rw [same]; exact ok.1.1.1 b.slot
  refine (Storage.noRevival _ _ ?_ (Bool.eq_false_iff.mpr dead) ops).2
  simpa [grow,moved,Storage.step,Storage.allocate,Storage.release] using Nat.lt_succ_of_lt old

end Practical.Hardening.Growth
