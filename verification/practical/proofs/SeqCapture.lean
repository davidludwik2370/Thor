import Std

namespace Practical.Seq
set_option autoImplicit false

-- A trace item records the operand position even when its event list is
-- empty. A result can itself be a tuple, a place or a callback identity.
variable {S E X V : Type}

abbrev Op (S E X V : Type) := S → S × List E × Sum X V
structure Observation (S E X V : Type) where
  state : S
  calls : List (Nat × List E)
  result : Sum X (List V)
  deriving DecidableEq

def source : List (Op S E X V) → Nat → S → Observation S E X V
  | [], _, s => ⟨s, [], .inr []⟩
  | op::ops, i, s =>
    match op s with
    | (t, es, .inl x) => ⟨t, [(i,es)], .inl x⟩
    | (t, es, .inr v) =>
      let r := source ops (i+1) t
      ⟨r.state, (i,es)::r.calls, r.result.map id (v :: ·)⟩

-- Lowered loop pushes one temporary per successful operand. No evaluation
-- of the suffix in the failed arm, including no reads of earlier temps.
def loop : List (Op S E X V) → Nat → S → List V → List (Nat × List E) → Observation S E X V
  | [], _, s, vs, log => ⟨s, log.reverse, .inr vs.reverse⟩
  | op::ops, i, s, vs, log =>
    match op s with
    | (t, es, .inl x) => ⟨t, ((i,es)::log).reverse, .inl x⟩
    | (t, es, .inr v) => loop ops (i+1) t (v::vs) ((i,es)::log)

def prepend (r : Observation S E X V) (vs : List V) (log : List (Nat × List E)) :=
  {r with calls := log.reverse ++ r.calls, result := r.result.map id (vs.reverse ++ ·)}

theorem invariant (ops : List (Op S E X V)) (i : Nat) (s : S) (vs : List V)
    (log : List (Nat × List E)) : loop ops i s vs log = prepend (source ops i s) vs log := by
  induction ops generalizing i s vs log with
  | nil => simp [loop, prepend, source]
  | cons op ops ih =>
    obtain ⟨t, es, x, eq⟩ : ∃ t es x, op s = (t, es, x) := ⟨_, _, _, rfl⟩
    cases x <;> simp [loop, source, eq, ih, prepend, List.reverse_cons]
    cases hr : (source ops (i+1) t).result <;> simp

theorem captured (ops : List (Op S E X V)) (i : Nat) (s : S) :
    loop ops i s [] [] = source ops i s := by
  rw [invariant]
  unfold prepend
  cases h : source ops i s with
  | mk s l v => cases v <;> simp

theorem positions (ops : List (Op S E X V)) (i : Nat) (s : S) :
    let r := source ops i s
    r.calls.map Prod.fst = List.range' i r.calls.length ∧
    match r.result with
    | .inr vs => r.calls.length = ops.length ∧ vs.length = ops.length
    | .inl _ => 0 < r.calls.length ∧ r.calls.length ≤ ops.length := by
  induction ops generalizing i s with
  | nil => simp [source]
  | cons op ops ih =>
    cases h : op s with
    | mk t q =>
      obtain ⟨es, x⟩ := q
      have recH := ih (i+1) t
      cases x with
      | inl x => simp [source, h]
      | inr v =>
        cases hr : (source ops (i+1) t).result <;>
          simp [source, h, hr, List.range'] at recH ⊢ <;> simp_all

theorem abrupt (ops tail : List (Op S E X V)) (i : Nat) (s : S) (x : X)
    (out : (source ops i s).result = .inl x) :
    loop (ops ++ tail) i s [] [] = source ops i s := by
  rw [captured]
  induction ops generalizing i s with
  | nil => simp [source] at out
  | cons op ops ih =>
    obtain ⟨t, es, r, h⟩ : ∃ t es r, op s = (t, es, r) := by
      exact ⟨_, _, _, rfl⟩
    cases r <;> simp [source, h] at out ⊢
    cases hr : (source ops (i+1) t).result <;> simp [hr] at out
    rw [ih (i+1) t (by rw [hr, out]), hr]
    simp
end Practical.Seq
