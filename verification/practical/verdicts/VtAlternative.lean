import VtComposition

namespace Practical.Verdicts.Alternative
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Vetting.Replay Native
variable {m : Machine}

-- One independently checked proof. There is deliberately no constructor
-- for trusting an entry verdict, attaching a leaf to a previous run, or
-- collecting the favorable pieces of two unsuccessful tables.
inductive Proof (m : Machine) where
  | absent
  | table (t : Table.Table m)
  | symbolic (s : Region.Symbolic m)
  | composed (c : Composition.Certificate m)

def check : Proof m → Bool
  | .absent => false
  | .table t => Table.check t
  | .symbolic _ | .composed _ => true

theorem sound {proof : Proof m} (ok : check proof) : Safe (memory m) := by
  cases proof with
  | absent => contradiction
  | table => exact Table.sound ok
  | symbolic s => exact Region.allLengths s
  | composed c => exact Composition.safe c

structure Review (m : Machine) where
  primary : Search.Search m
  other : Proof m := .absent

def replaced : Queue.Log := ⟨[.invariant],.invariant,none⟩

def output (r : Review m) :=
  let l := Search.result r.primary
  if l.answer == .unresolved && check r.other then replaced else l

variable {r : Review m}

theorem history : visit 1 pathLimit false (output r).visits = some (output r).answer := by
  simp only [output]
  split
  · rfl
  · exact Search.log

theorem exhausted (ok : (output r).answer = .exhausted) :
    (Search.result r.primary).answer = .exhausted ∧ Safe (memory m) := by
  simp only [output] at ok
  split at ok
  · contradiction
  · exact ⟨ok,Search.closed ok⟩

theorem independent (ok : (output r).answer = .invariant) :
    (Search.result r.primary).answer = .unresolved ∧ check r.other ∧
    (output r).visits = [.invariant] ∧ Safe (memory m) := by
  simp only [output] at *
  split at *
  · rename_i hit
    obtain ⟨unresolved,pass⟩ := Bool.and_eq_true_iff.mp hit
    exact ⟨beq_iff_eq.mp unresolved,pass,by rw [ite_eq_left hit]; rfl,sound pass⟩
  · exact (Search.noShortcut ok).elim

theorem violation {tr} (hit : (output r).answer = .witnessed tr) :
    Failure (memory m) tr ∧ ∃ w, Path.witness m w tr := by
  simp only [output] at hit
  split at hit
  · contradiction
  · have bad := Search.failed hit
    exact ⟨bad,Path.failure.mp bad⟩

theorem gap :
    (output r).answer = .unresolved ↔
    (Search.result r.primary).answer = .unresolved ∧ check r.other = false := by
  simp only [output,Bool.and_eq_true,beq_iff_eq]
  split <;> simp_all [replaced]

theorem incomplete (left : (output r).answer = .unresolved) :
    (output r).reason.isSome := by
  have h := gap.mp left
  simpa [output,h.2] using Search.reason h.1

theorem keepFailure {tr} (hit : (Search.result r.primary).answer = .witnessed tr) :
    (output r).answer = .witnessed tr ∧ check r.other = false := by
  constructor
  · simp [output,hit]
  · cases pass : check r.other with
    | false => rfl
    | true => exact (incompatible (sound pass) (Search.failed hit)).elim

end Practical.Verdicts.Alternative
