import HSummary
import CallTargets

namespace Practical.Hardening.Dispatch
open Practical.Calls.Targets
open Practical.Hardening.Storage Practical.Hardening.Summary
set_option autoImplicit false

-- A target key includes the substitution. The table holds values, not
-- expressions to re-evaluate when a saved callback is finally invoked.
variable {K : Type}

def atIndex (table : Env K) (lo width i : Nat) : Expr K :=
  if i < width ∧ lo + width ≤ table.length then
    (table[lo+i]?).elim .unknown Expr.literal
  else .unknown

theorem slice (table : Env K) (lo width i : Nat)
    (validSlice : lo + width ≤ table.length) (inside : i < width) (v : Option K) :
    let j := lo + i
    let updated := table.set j v
    atIndex updated 0 updated.length j = .literal v ∧
    atIndex updated lo width i = .literal v ∧
    ∀ k, k ≠ j → updated[k]? = table[k]? := by
  have bound : lo + i < table.length := by omega
  dsimp only
  simp [atIndex,validSlice,inside,bound]
  intro k ne
  exact List.getElem?_set_ne (Ne.symm ne)

theorem saved {table : Env K} {lo width i : Nat} {v : Option K}
    (before : atIndex table lo width i = .literal v) (later : Env K) (seen : Option K) :
    Eval later (atIndex table lo width i) seen ↔ seen = v := by
  rw [before]
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .value

-- Target-specific records are paired, so the cleanup or output evidence
-- for one specialization cannot pay for another. Inputs here are normal
-- exits at a fixed call, already resolved to the caller's ticket space.
structure Exit where
  firstFresh : Nat
  start : State
  pending : List Action
  result : Slots
  released : List Nat
  forwarded : List Nat

def finish (e : Exit) := e.pending.reverse.foldl step e.start

def acceptable (shape : List Bool) (e : Exit) :=
  check e.pending.reverse [e.start] && valid e.firstFresh shape e.result &&
    (owners e.result).all (fun o => decide (o < (finish e).next) && (finish e).live o) &&
    paid e.result e.released e.forwarded

def verifyCall (env : Env K) (expr : Expr K) (shape : List Bool)
    (records : K → Option (List Exit)) :=
  verify true false env expr fun k =>
    (records k).any fun exits => !exits.isEmpty && exits.all (acceptable shape)

theorem characterise (env : Env K) (expr : Expr K) (shape records) :
    verifyCall env expr shape records ↔
      walk env expr (fun _ => true) ∧
      ∀ v, Eval env expr v → ∃ k exits, v = some k ∧ records k = some exits ∧
        exits ≠ [] ∧ ∀ e ∈ exits, acceptable shape e := by
  let test (v : Option K) := v.elim false fun k =>
    (records k).any fun exits => !exits.isEmpty && exits.all (acceptable shape)
  have iff (v : Option K) : test v ↔ ∃ k exits, v = some k ∧ records k = some exits ∧
        exits ≠ [] ∧ ∀ e ∈ exits, acceptable shape e := by
    cases v with
    | none => simp [test]
    | some k =>
      cases h : records k with
      | none => simp [test,h]
      | some es => simp [test,h,List.all_eq_true]
  change walk env expr test ↔ _
  exact ⟨fun h => ⟨monotone h (fun _ _ _ => rfl),fun v ev => (iff v).mp (every ev h)⟩,
    fun ⟨known,all⟩ => sufficient known fun v ev => (iff v).mpr (all v ev)⟩

theorem selected {env : Env K} {expr shape records k}
    (ok : verifyCall env expr shape records) (chosen : Eval env expr (some k)) :
    ∃ exits, records k = some exits ∧ exits ≠ [] ∧ ∀ e ∈ exits,
      register e.pending e.start ∧ e.result.map Option.isSome = shape ∧
      (∀ o, o < e.firstFresh → some o ∉ e.result) ∧
      (∀ o ∈ owners e.result, o < (finish e).next ∧ (finish e).live o) ∧
      (e.released ++ e.forwarded).Nodup ∧
      ∀ o, some o ∈ e.result ↔ o ∈ e.released ∨ o ∈ e.forwarded := by
  obtain ⟨j,es,same,found,nonempty,all⟩ := ((characterise _ _ _ _).mp ok).2 _ chosen
  cases same
  refine ⟨es,found,nonempty,?_⟩
  intro e h
  have accepted := all e h
  simp only [acceptable,Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨run,layout⟩,alive⟩,done⟩ := accepted
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at alive
  have shapeEq := layout
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at shapeEq
  exact ⟨(deferred _ _).mp run _ List.mem_cons_self,shapeEq.1.1,
    fun _ past => notBorrowed layout past,alive,custody layout done⟩

end Practical.Hardening.Dispatch
