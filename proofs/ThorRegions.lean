import ThorSafety

/- Resolved storage obligations. A slot can be reused. Its epoch cannot.
   Type identifiers denote fully specialized layouts. Flatten a finite graph
   to its reachable views, including shallow keys/values, not just owners.
   The caller supplies that enumeration and the initial live heap. -/
namespace ThorRegions

inductive Kind where
  | scalar (ty : Nat)
  | bytes
  | table (key value : Nat)
  | keys (key : Nat)
  | pointer (ty : Nat)
  | column (field ty : Nat)
  | limbs
  deriving DecidableEq

structure Block where
  epoch : Nat
  kind : Kind
  capacity : Nat
  initialized : Nat
  live : Bool
  mutable : Bool

abbrev Heap := Nat → Block

structure Ref where
  slot : Nat
  epoch : Nat
  kind : Kind
  base : Nat
  size : Nat
  writable : Bool
  deriving DecidableEq

def Valid (h : Heap) (v : Ref) : Prop :=
  let b := h v.slot
  b.live ∧ v.epoch = b.epoch ∧ v.kind = b.kind ∧
    v.base + v.size ≤ b.initialized ∧ b.initialized ≤ b.capacity ∧
    (v.writable → b.mutable)

def subview (v : Ref) (lo hi : Nat) (write : Bool) : Ref :=
  { v with base := v.base + lo, size := hi - lo, writable := v.writable && write }

theorem nested {h v} (valid : Valid h v) {lo hi : Nat} (order : lo ≤ hi)
    (limit : hi ≤ v.size) (write : Bool) :
    Valid h (subview v lo hi write) := by
  obtain ⟨a,b,c,d,e,f⟩ := valid
  exact ⟨a,b,c,by simp only [subview]; omega,e,fun w => f (Bool.and_eq_true_iff.mp w).1⟩

-- The implementation uses subtraction and checks the offset before it.
-- Saturating subtraction alone would accept empty views beyond the end.
def header (h : Heap) (v : Ref) : Bool :=
  let b := h v.slot
  b.live && decide (v.epoch = b.epoch) && decide (v.kind = b.kind) &&
    decide (v.base ≤ b.initialized) && decide (v.size ≤ b.initialized - v.base) &&
    decide (b.initialized ≤ b.capacity) && (!v.writable || b.mutable)

theorem header_exact (h v) : header h v = true ↔ Valid h v := by
  simp only [header,Valid,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    Bool.not_eq_true',and_assoc]
  cases v.writable <;> simp <;> grind

def graph (h : Heap) (views : List Ref) := views.all (header h)

theorem graph_exact (h views) : graph h views = true ↔ ∀ v ∈ views, Valid h v := by
  simp [graph, List.all_eq_true,header_exact]

def locate (h : Heap) (v : Ref) (i : Nat) (write : Bool) : Option (Nat × Nat) :=
  if header h v && decide (i < v.size) && (!write || v.writable)
  then some (v.slot,v.base+i) else none

theorem address {h v i write a} (ok : locate h v i write = some a) :
    Valid h v ∧ i < v.size ∧ (write → v.writable) ∧
    a = (v.slot,v.base+i) ∧ a.2 < (h a.1).initialized := by
  unfold locate at ok
  split at ok <;> try contradiction
  rename_i accepted
  simp only [Bool.and_eq_true,header_exact,decide_eq_true_eq] at accepted
  obtain ⟨⟨hv,lt⟩,perm⟩ := accepted
  cases ok
  have bound := hv.2.2.2.1
  exact ⟨hv,lt,by cases write <;> simp_all, rfl, by dsimp; omega⟩

theorem overlap {a b : Ref} (same : a.slot = b.slot)
    {x : Nat} (ia : a.base ≤ x) (ua : x < a.base+a.size)
    (ib : b.base ≤ x) (ub : x < b.base+b.size)
    {h : Heap} (ha : Valid h a) (hb : Valid h b) :
    locate h a (x-a.base) false = some (a.slot,x) ∧
    locate h b (x-b.base) false = some (a.slot,x) ∧ a.epoch = b.epoch := by
  have epoch : a.epoch = b.epoch := ha.2.1.trans (by rw [same]; exact hb.2.1.symm)
  have l : x-a.base < a.size := by omega
  have r : x-b.base < b.size := by omega
  simp [locate,(header_exact ..).mpr ha,(header_exact ..).mpr hb,l,r,same,
    Nat.add_sub_of_le ia,Nat.add_sub_of_le ib,epoch]

-- A release or relocating resize increments the old generation even if
-- the allocator returns exactly the same numerical address.
def replace (h : Heap) (x : Nat) (fresh : Block) : Heap := fun y =>
  if y = x then {fresh with epoch := (h x).epoch + 1} else h y

def retire (h : Heap) (x : Nat) : Heap := replace h x {h x with live := false}

theorem expires {h v} (valid : Valid h v) (fresh : Block) :
    ¬ Valid (replace h v.slot fresh) v := by
  intro ok
  have before := valid.2.1
  have after := ok.2.1
  simp [replace,before] at after

theorem stale_edge {h v views} (valid : Valid h v) (mem : v ∈ views) (fresh : Block) :
    graph (replace h v.slot fresh) views = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => expires valid fresh ((graph_exact ..).mp ok v mem)

theorem frame {h v x} (other : v.slot ≠ x) (fresh : Block) :
    Valid (replace h x fresh) v ↔ Valid h v := by
  simp [Valid,replace,other]

-- A construction attempt returns a fresh identity or fails. Stop at the
-- first failure. Source scopes unwind as recursion returns. The emitted
-- strategy registers each successful acquisition on a LIFO stack.
inductive Result where
  | ready (owners : List Nat)
  | failed (released : List Nat)
  deriving DecidableEq

def construct : List (Option Nat) → Result
  | [] => .ready []
  | none::_ => .failed []
  | some x::xs => match construct xs with
    | .ready ys => .ready (x::ys)
    | .failed ys => .failed (ys ++ [x])

def register : List (Option Nat) → List Nat → Result
  | [],stack => .ready stack.reverse
  | none::_,stack => .failed stack
  | some x::xs,stack => register xs (x::stack)

theorem initialization (xs : List (Option Nat)) (stack : List Nat) :
    register xs stack = match construct xs with
    | .ready ys => .ready (stack.reverse ++ ys)
    | .failed ys => .failed (ys ++ stack) := by
  induction xs generalizing stack with
  | nil => simp [register,construct]
  | cons x xs ih =>
    cases x with
    | none => simp [register,construct]
    | some x =>
      rw [register,ih,construct]
      cases construct xs <;> simp

theorem partial_failure (xs : List Nat) (rest : List (Option Nat)) :
    register (xs.map some ++ none::rest) [] = .failed xs.reverse := by
  have failure : construct (xs.map some ++ none::rest) = .failed xs.reverse := by
    induction xs <;> simp_all [construct]
  rw [initialization, failure]
  simp

end ThorRegions
