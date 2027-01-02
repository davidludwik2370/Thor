import HRoute

namespace Practical.Hardening.Projection
open Practical.Hardening
set_option autoImplicit false

-- A copied slice freezes a generation and interval. A saved pointer to
-- a header, instead, must load that cell again on each use.
structure View where
  gen : Nat
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

structure Heap where
  state : Storage.State
  cell : Nat → Nat → Option View

def Valid (h : Heap) := Storage.Valid h.state ∧
  ∀ g i v, h.cell g i = some v → v.gen < h.state.next

def window (v : View) (lo hi : Nat) : Option View :=
  if lo ≤ hi ∧ hi ≤ v.size then some ⟨v.gen, v.start + lo, hi - lo⟩ else none

theorem intervals (v : View) {lo hi i j : Nat} (a : lo ≤ hi) (b : hi ≤ v.size)
    (c : i ≤ j) (d : j ≤ hi-lo) :
    (window v lo hi).bind (fun w => window w i j) = window v (lo+i) (lo+j) := by
  simp [window,a,b,c,d,show lo+i ≤ lo+j by omega,show lo+j ≤ v.size by omega,Nat.add_assoc]
  omega

-- Only valid element reads count here. Bounds traps and empty cells
-- yield no readable result. A scalar leaf has no more child projections.
def probe (h : Heap) (last : Nat) : View → List Nat → Option (Nat × Nat)
  | v, [] => if h.state.live v.gen && last < v.size then some (v.gen,v.start+last) else none
  | v, i::is => if h.state.live v.gen && i < v.size then
      (h.cell v.gen (v.start+i)).bind fun child => probe h last child is
    else none

inductive Access (h : Heap) (last : Nat) : View → List Nat → (Nat × Nat) → Prop where
  | leaf {v : View} : h.state.live v.gen → last < v.size →
      Access h last v [] (v.gen,v.start+last)
  | step {v : View} {i child rest a} : h.state.live v.gen → i < v.size →
      h.cell v.gen (v.start+i) = some child → Access h last child rest a →
      Access h last v (i::rest) a

theorem exact (h : Heap) (last : Nat) (v : View) (is : List Nat) (a : Nat × Nat) :
    probe h last v is = some a ↔ Access h last v is a := by
  induction is generalizing v with
  | nil =>
    constructor
    · simp only [probe,Bool.and_eq_true,decide_eq_true_eq]
      split
      · rename_i yes
        rintro eq
        cases eq
        exact .leaf yes.1 yes.2
      · simp
    · intro run
      cases run with
      | leaf live bound => simp [probe,live,bound]
  | cons i rest ih =>
    constructor
    · simp only [probe,Bool.and_eq_true,decide_eq_true_eq]
      split
      · rename_i yes
        intro eq
        obtain ⟨child,slot,read⟩ := Option.bind_eq_some_iff.mp eq
        exact .step yes.1 yes.2 slot ((ih child).mp read)
      · simp
    · intro run
      cases run with
      | step live bound slot read => simp [probe,live,bound,slot, (ih _).mpr read]

theorem leafLive {h last v is a} (p : Access h last v is a) : h.state.live a.1 := by
  induction p with
  | leaf live _ => exact live
  | step _ _ _ _ ih => exact ih

theorem deadPrefix (h : Heap) (v : View) (dead : h.state.live v.gen = false)
    (last : Nat) (is : List Nat) : probe h last v is = none := by
  cases is <;> simp [probe,dead]

theorem windowRead (h : Heap) (v : View) {lo hi i : Nat} (a : lo ≤ hi) (b : hi ≤ v.size)
    (c : i < hi-lo) (rest : List Nat) (last : Nat) :
    (window v lo hi).bind (fun w => probe h last w (i::rest)) =
      probe h last v ((lo+i)::rest) := by
  simp [window,a,b,probe,c,show lo+i < v.size by omega,Nat.add_assoc]

def write (h : Heap) (g i : Nat) (child : Option View) : Heap :=
  {h with cell := fun k j => if k = g ∧ j = i then child else h.cell k j}

theorem written (h : Heap) (g i : Nat) (child : Option View) :
    (write h g i child).cell g i = child ∧ (write h g i child).state = h.state ∧
    ∀ k j, k ≠ g ∨ j ≠ i → (write h g i child).cell k j = h.cell k j := by
  simp [write]; grind

theorem validWrite {h : Heap} (ok : Valid h) (g i : Nat) (child : Option View)
    (bound : ∀ v, child = some v → v.gen < h.state.next) : Valid (write h g i child) := by
  refine ⟨ok.1, ?_⟩
  intro k j v eq
  simp only [write] at eq
  split at eq
  · exact bound _ eq
  · exact ok.2 _ _ _ eq

-- Only facts on the route need to agree. No disjointness assumption
-- between unrelated siblings, nor any tree/acyclicity assumption.
def SameOn (h t : Heap) : View → List Nat → Prop
  | v, [] => t.state.live v.gen = h.state.live v.gen
  | v, i::rest => t.state.live v.gen = h.state.live v.gen ∧
    t.cell v.gen (v.start+i) = h.cell v.gen (v.start+i) ∧
    ∀ w, h.cell v.gen (v.start+i) = some w → SameOn h t w rest

theorem frame {h t v is} (same : SameOn h t v is) (last : Nat) :
    probe t last v is = probe h last v is := by
  induction is generalizing v with
  | nil => simp only [SameOn] at same; simp [probe,same]
  | cons i rest ih =>
    simp only [SameOn] at same
    simp only [probe,same.1,same.2.1]
    cases eq : h.cell v.gen (v.start+i) with
    | none => rfl
    | some w => simp [ih (same.2.2 w eq)]

def untouched (h : Heap) (g i : Nat) : View → List Nat → Prop
  | _, [] => True
  | v, j::rest => (v.gen ≠ g ∨ v.start+j ≠ i) ∧
    ∀ w, h.cell v.gen (v.start+j) = some w → untouched h g i w rest

theorem unmodified {h g i v is} (away : untouched h g i v is) (child : Option View) (last : Nat) :
    probe (write h g i child) last v is = probe h last v is := by
  apply frame
  induction is generalizing v with
  | nil => rfl
  | cons j rest ih =>
    simp only [untouched] at away
    exact ⟨rfl,(written h g i child).2.2 _ _ away.1,fun w eq => ih (away.2 w eq)⟩

end Practical.Hardening.Projection
