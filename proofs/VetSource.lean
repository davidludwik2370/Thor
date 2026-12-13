/-
A proof checker for the ordinary-buffer fragment of Thor. The source adapter
supplies identifiers, literal bounds and the structured statements. Unlike
the trace model, the checker must discover the alias identities, allocations
and control-flow paths itself. See tools/check_vet_source.py.
-/
import VetAccess

namespace VetSource
open VetAccess

deriving instance DecidableEq for View

structure State where
  slots : List (Nat × View) := []
  -- The index is a generation. Only nonempty buffers are admitted. Zero
  -- denotes a retired generation, which is never recycled.
  heap : List Nat := []
  deriving DecidableEq

def State.size (s : State) (id : Nat) := s.heap[id]?.getD 0
def State.get (s : State) (x : Nat) := s.slots.lookup x
def State.put (s : State) (x : Nat) (v : View) : State :=
  {s with slots := (x,v) :: s.slots}
def State.make (s : State) (x n : Nat) : State :=
  ⟨(x, ⟨s.heap.length,0,n⟩) :: s.slots, s.heap ++ [n]⟩
def State.drop (s : State) (id : Nat) : State := {s with heap := s.heap.set id 0}

theorem fresh (s : State) (x n : Nat) :
    s.size s.heap.length = 0 ∧ (s.make x n).size s.heap.length = n ∧
    (s.make x n).get x = some ⟨s.heap.length,0,n⟩ := by
  simp [State.make, State.size, State.get]

theorem old_unchanged (s : State) (x n i : Nat) (old : i < s.heap.length) :
    (s.make x n).size i = s.size i := by
  simp [State.make, State.size, List.getElem?_append_left old]

theorem retire_exact (s : State) (i j : Nat) :
    (s.drop i).size j = if i = j then 0 else s.size j := by
  by_cases eq : i = j
  · subst j
    by_cases h : i < s.heap.length
    · simp [State.drop, State.size, List.getElem?_set_self h]
    · simp [State.drop, State.size, Nat.le_of_not_gt h]
  · simp [State.drop, State.size, eq, List.getElem?_set_ne eq]

inductive Action where
  | make (dst len : Nat)
  | copy (dst src : Nat)
  | slice (dst src lo : Nat) (hi : Option Nat)
  | touch (src i : Nat)  -- read or write of a scalar element
  | free (src : Nat)

def State.active (s : State) (v : View) : Bool :=
  decide (0 < s.size v.id ∧ v.start + v.len ≤ s.size v.id)

def accept (op : Op) (valid live next : Bool) : Bool :=
  match check op valid live with
  | .allow => next
  | .trap => true
  | _ => false

def useSlot (s : State) (x : Nat) (k : View → Bool) : Bool :=
  match s.get x with
  | some v => k v
  | none => false

def Action.test (a : Action) (s : State) (k : State → Bool) : Bool :=
  match a with
  | .make x n => decide (0 < n) && k (s.make x n)
  | .copy x y => useSlot s y fun v => k (s.put x v)
  | .slice x y lo hi => useSlot s y fun v =>
      let u := hi.getD v.len
      accept .project (decide (lo ≤ u ∧ u ≤ v.len)) (s.active v)
        (k (s.put x (subview v lo u)))
  | .touch y i => useSlot s y fun v =>
      accept .access (decide (i < v.len)) (s.active v) (k s)
  | .free y => useSlot s y fun v =>
      accept .release (decide (v.start = 0 ∧ v.len = s.size v.id))
        (s.active v) (k (s.drop v.id))

-- This independent specification includes absolute bounds in the allocation.
-- A failed checked index/slice terminates the path before memory is touched.
def Action.Pre (a : Action) (s : State) (q : State → Prop) : Prop :=
  match a with
  | .make x n => 0 < n ∧ q (s.make x n)
  | .copy x y => ∃ v, s.get y = some v ∧ q (s.put x v)
  | .slice x y lo hi => ∃ v, s.get y = some v ∧
      let u := hi.getD v.len
      (lo ≤ u ∧ u ≤ v.len → 0 < s.size v.id ∧ Fits s.size v ∧
        Fits s.size (subview v lo u) ∧ q (s.put x (subview v lo u)))
  | .touch y i => ∃ v, s.get y = some v ∧
      (i < v.len → 0 < s.size v.id ∧ Fits s.size v ∧ v.start + i < s.size v.id ∧ q s)
  | .free y => ∃ v, s.get y = some v ∧ 0 < s.size v.id ∧ v.start = 0 ∧
      v.len = s.size v.id ∧ q (s.drop v.id)

theorem action_exact (a : Action) (s : State) (k : State → Bool) :
    a.test s k = true ↔ a.Pre s (fun t => k t = true) := by
  cases a with
  | make => simp [Action.test, Action.Pre]
  | copy x y => cases h : s.get y <;> simp [Action.test, Action.Pre, useSlot, h]
  | slice x y lo hi =>
    cases h : s.get y with
    | none => simp [Action.test, Action.Pre, useSlot, h]
    | some v =>
      by_cases b : lo ≤ hi.getD v.len ∧ hi.getD v.len ≤ v.len
      · have sub (fit : Fits s.size v) : Fits s.size (subview v lo (hi.getD v.len)) := by
          simp [Fits, subview] at fit ⊢
          omega
        simp [Action.test, Action.Pre, useSlot, h, b.1, b.2, accept, check, State.active, Fits] at *
        grind
      · simp [Action.test, Action.Pre, useSlot, h, b, accept, check] <;> grind
  | touch y i =>
    cases h : s.get y with
    | none => simp [Action.test, Action.Pre, useSlot, h]
    | some v =>
      by_cases b : i < v.len <;>
        simp [Action.test, Action.Pre, useSlot, h, b, accept, check, State.active, Fits] <;> grind
  | free y =>
    cases h : s.get y <;>
      simp [Action.test, Action.Pre, useSlot, h, accept, check, State.active] <;> grind

theorem strengthen (a : Action) (s : State) {p q : State → Prop}
    (h : ∀ t, p t → q t) (ok : a.Pre s p) : a.Pre s q := by
  cases a <;> simp only [Action.Pre] at * <;> grind

inductive Exit where
  | fall
  | ret (value : Option View)

-- Each constructor supplies an executable checker, a logical specification
-- and a proof relating them for *any* continuation, including caller cleanup.
structure Code where
  test : State → (State → Exit → Bool) → Bool
  Pre : State → (State → Exit → Prop) → Prop
  sound : ∀ s (k : State → Exit → Bool) (q : State → Exit → Prop), (∀ t e, k t e = true → q t e) → test s k = true → Pre s q

def done : Code where
  test s k := k s .fall
  Pre s q := q s .fall
  sound s _ _ h := h s .fall

def act (a : Action) : Code where
  test s k := a.test s fun t => k t .fall
  Pre s q := a.Pre s fun t => q t .fall
  sound s _ _ h ok := strengthen a s (fun t => h t .fall) ((action_exact ..).mp ok)

def seq (a b : Code) : Code where
  test s k := a.test s fun t e => match e with
    | .fall => b.test t k
    | .ret v => k t (.ret v)
  Pre s q := a.Pre s fun t e => match e with
    | .fall => b.Pre t q
    | .ret v => q t (.ret v)
  sound s k q h ok := by
    refine a.sound s _ _ ?_ ok
    intro t e
    cases e with
    | fall => exact b.sound t k q h
    | ret v => exact h t (.ret v)

def safe (c : Code) : Bool := c.test {} (fun _ _ => true)
theorem safe_of_check (c : Code) (ok : safe c = true) :
    c.Pre {} (fun _ _ => True) :=
  c.sound _ _ _ (fun _ _ _ => trivial) ok

-- Branches may overapproximate the source predicate. An omitted default
-- arm is a fallthrough, never permission to drop the continuation.
def fork (left right : Code) : Code where
  test s k := left.test s k && right.test s k
  Pre s q := left.Pre s q ∧ right.Pre s q
  sound s k q h ok := by
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨left.sound s k q h l, right.sound s k q h r⟩

def leave : Code where
  test s k := k s (.ret none)
  Pre s q := q s (.ret none)
  sound s _ _ h := h s (.ret none)

def result (x : Nat) : Code where
  test s k := useSlot s x fun v => k s (.ret (some v))
  Pre s q := ∃ v, s.get x = some v ∧ q s (.ret (some v))
  sound s k q h ok := by
    cases read : s.get x with
    | none => simp [useSlot, read] at ok
    | some v => exact ⟨v, rfl, h _ _ (by simpa [useSlot, read] using ok)⟩

-- A registration wraps only the remaining suffix of this scope. All normal
-- exits run it, including an early return. The slot is read at exit time.
def unwind (x : Nat) (body : Code) : Code where
  test s k := body.test s fun t e => (Action.free x).test t fun u => k u e
  Pre s q := body.Pre s fun t e => (Action.free x).Pre t fun u => q u e
  sound s k q h ok := by
    refine body.sound s _ _ ?_ ok
    intro t e release
    exact strengthen _ _ (fun u => h u e) ((action_exact ..).mp release)

theorem return_stops (s : State) (later : Code) (q : State → Exit → Prop) :
    (seq leave later).Pre s q ↔ q s (.ret none) := Iff.rfl

theorem last_registered_first (x y : Nat) (c : Code) (s : State) (q : State → Exit → Prop) :
    (unwind x (unwind y c)).Pre s q ↔ c.Pre s (fun t e =>
      (Action.free y).Pre t fun u => (Action.free x).Pre u fun w => q w e) := Iff.rfl

-- The adapter uses globally fresh slots for lexical declarations. Discard
-- local headers on either exit, retaining writes through outer names.
def State.hide (s : State) (x : Nat) : State :=
  {s with slots := s.slots.filter (fun entry => entry.1 != x)}

def scope (x : Nat) (body : Code) : Code where
  test s k := body.test s fun t e => k (t.hide x) e
  Pre s q := body.Pre s fun t e => q (t.hide x) e
  sound s _ _ h ok := body.sound s _ _ (fun t => h (t.hide x)) ok

-- A separate normal-exit obligation. Dropping a binding never pays a debt.
-- A trap is terminal in both checks and is not a normal exit.
def clean (c : Code) : Bool :=
  c.test {} fun t _ => t.heap.all (· == 0)

def NoLeak (s : State) : Prop := ∀ i, s.size i = 0

theorem all_retired (s : State) (h : s.heap.all (· == 0) = true) : NoLeak s := by
  intro i
  unfold State.size
  cases hi : s.heap[i]? with
  | none => rfl
  | some n =>
    have entry := List.mem_of_getElem? hi
    have z := List.all_eq_true.mp h n entry
    simpa using z

theorem clean_of_check (c : Code) (ok : clean c = true) :
    c.Pre {} (fun t _ => NoLeak t) :=
  c.sound _ _ _ (fun t _ => all_retired t) ok

-- The sole surviving new allocation may be passed on only by its entire
-- live view. Older generations must retain exactly the same extents.
def returnsOwner (before after : State) (v : View) : Prop :=
  before.heap.length ≤ v.id ∧ v.start = 0 ∧ v.len = after.size v.id ∧
  0 < v.len ∧ ∀ i, i ≠ v.id → after.size i = before.size i

theorem transfer_then_free (s t : State) (v : View) (h : returnsOwner s t v) :
    ∀ i, (t.drop v.id).size i = s.size i := by
  intro i
  rw [retire_exact]
  split
  next eq =>
    subst i
    simp [State.size, List.getElem?_eq_none h.1]
  next ne => exact h.2.2.2.2 i (Ne.symm ne)

theorem returned_alias_is_dead (t : State) (owner alias : View) (h : alias.id = owner.id) :
    (t.drop owner.id).active alias = false := by
  simp [State.active, retire_exact, h]

-- Single-argument helpers share only the heap with their caller. The
-- continuation receives the returned header after all cleanup has finished.
def enter (s : State) (v : View) : State := ⟨[(0,v)],s.heap⟩
def resume (s t : State) (dst : Nat) (v : View) : State :=
  {s with heap := t.heap}.put dst v

def call (dst arg : Nat) (callee : Code) : Code where
  test s k := useSlot s arg fun v => callee.test (enter s v) fun t e =>
    match e with
    | .ret (some w) => t.active w && k (resume s t dst w) .fall
    | _ => false
  Pre s q := ∃ v, s.get arg = some v ∧ callee.Pre (enter s v) (fun t e =>
    match e with
    | .ret (some w) => 0 < t.size w.id ∧ Fits t.size w ∧ q (resume s t dst w) .fall
    | _ => False)
  sound s k q h ok := by
    cases read : s.get arg with
    | none => simp [useSlot, read] at ok
    | some v =>
      simp only [useSlot, read] at ok
      refine ⟨v, rfl, callee.sound _ _ _ ?_ ok⟩
      intro t e
      match e with
      | .ret (some w) =>
        simp only [Bool.and_eq_true, State.active, decide_eq_true_eq, Fits]
        exact fun ht => ⟨ht.1.1, ht.1.2, h _ _ ht.2⟩
      | .ret none | .fall => simp

-- Summarize a projection by its relative endpoints. The proof is parametric
-- in the entire caller state, including a subview of a much larger owner.
def projecting (lo : Nat) (hi : Option Nat) : Code :=
  seq (act (.slice 1 0 lo hi)) (result 1)

theorem borrow_contract (dst arg lo : Nat) (hi : Option Nat) (s : State)
    (q : State → Exit → Prop) :
    (call dst arg (projecting lo hi)).Pre s q ↔
      (act (.slice dst arg lo hi)).Pre s q := by
  simp [call, projecting, seq, act, result, Action.Pre, enter, State.get, State.put,
        State.size, resume, subview, Fits]
  apply exists_congr
  intro v
  grind

def borrow (dst arg lo : Nat) (hi : Option Nat) : Code where
  test := (act (.slice dst arg lo hi)).test
  Pre := (call dst arg (projecting lo hi)).Pre
  sound s k q h ok := (borrow_contract ..).mpr ((act (.slice dst arg lo hi)).sound s k q h ok)

theorem fresh_transfer (s : State) (x n : Nat) (pos : 0 < n) :
    returnsOwner s (s.make x n) ⟨s.heap.length,0,n⟩ := by
  refine ⟨Nat.le_refl _, rfl, (fresh s x n).2.1.symm, pos, ?_⟩
  intro i ne
  change i ≠ s.heap.length at ne
  by_cases old : i < s.heap.length
  · exact old_unchanged s x n i old
  · have gt : s.heap.length + 1 ≤ i := by omega
    simp [State.size, State.make, gt, Nat.le_of_not_gt old]

-- A fresh result grants the caller one whole new generation, with
-- precisely the same continuation as allocating directly in the caller.
def allocating (n : Nat) : Code := seq (act (.make 1 n)) (result 1)

theorem owner_contract (dst arg n : Nat) (s : State) (q : State → Exit → Prop) :
    (call dst arg (allocating n)).Pre s q ↔
    (∃ v, s.get arg = some v) ∧ (act (.make dst n)).Pre s q := by
  simp [call, allocating, seq, act, result, Action.Pre, enter, State.get, State.put,
        State.make, State.size, resume, Fits]

def supply (dst arg n : Nat) : Code where
  test s k := useSlot s arg fun _ => (act (.make dst n)).test s k
  Pre := (call dst arg (allocating n)).Pre
  sound s k q h ok := by
    apply (owner_contract ..).mpr
    cases read : s.get arg with
    | none => simp [useSlot, read] at ok
    | some v =>
      refine ⟨⟨v,rfl⟩,(act (.make dst n)).sound s k q h ?_⟩
      simpa [useSlot, read] using ok

-- A loop index may have any natural value. The bounds check cuts off a
-- failing access. A successful scalar store cannot change a slice header.
def indexed (x : Nat) : Code where
  test s k := useSlot s x fun v => s.active v && k s .fall
  Pre s q := ∀ i, (act (.touch x i)).Pre s q
  sound s k q h ok := by
    intro i
    cases read : s.get x with
    | none => simp [useSlot, read] at ok
    | some v =>
      simp only [useSlot, read, Bool.and_eq_true, State.active, decide_eq_true_eq] at ok
      refine ⟨v,read,fun inside => ⟨ok.1.1, ok.1.2, ?_, h s .fall ok.2⟩⟩
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) ok.1.2

def unroll (body : Code) : Nat → Code
  | 0 => done
  | n+1 => seq body (unroll body n)

-- The induction allows early returns with a different heap. Only a
-- continuing iteration has to restore the invariant at the loop head.
theorem invariant (body : Code) (s : State) (k : State → Exit → Bool)
    (q : State → Exit → Prop) (h : ∀ t e, k t e = true → q t e)
    (base : k s .fall = true)
    (step : body.test s (fun t e => match e with
      | .fall => decide (t = s)
      | .ret v => k t (.ret v)) = true) :
    ∀ n, (unroll body n).Pre s q := by
  intro n
  induction n with
  | zero => exact h s .fall base
  | succ n ih =>
    refine body.sound s _ _ ?_ step
    intro t e
    cases e with
    | fall =>
      intro eq
      have same : t = s := of_decide_eq_true eq
      subst t
      exact ih
    | ret v => exact h t (.ret v)

def loop (body : Code) : Code where
  test s k := k s .fall && body.test s (fun t e => match e with
    | .fall => decide (t = s)
    | .ret v => k t (.ret v))
  Pre s q := ∀ n, (unroll body n).Pre s q
  sound s k q h ok := by
    obtain ⟨base,step⟩ := Bool.and_eq_true_iff.mp ok
    exact invariant body s k q h base step

end VetSource
