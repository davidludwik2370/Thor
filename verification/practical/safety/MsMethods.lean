import MsCut

namespace Practical.Memory.Methods
open PartC Production Production.Standard Flow Vetting
open Practical.Verdicts
set_option autoImplicit false

-- Each of the four independent region methods can supply fragments.
-- No certificate for a later method can stand in for a missing
-- successor in another. A missing entry or missing choice is fatal.
variable {m : Machine}

theorem attach {q : Config m} {k n e next}
    (tested : Region.test (m := m) k n q.1 next e) :
    Cut.link q (fun t => next t) e := by
  cases e with
  | inl stop => cases stop <;> first | trivial | contradiction
  | inr op =>
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp tested
    exact ⟨.simple k n ok,more⟩

def lift (s : Region.Symbolic m) : Cut.Proof m where
  choices := s.plan
  first := s.first
  starts := s.starts
  heads q := s.cover q
  opened q inside := ⟨0,s.enters q inside⟩
  repeatable q hit := by
    obtain ⟨n,tested⟩ := s.rows q hit
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp tested
    refine ⟨0,?_⟩
    rw [Cut.walk]
    refine ⟨attach first,fun fork => attach (k := s.method) (n := n) ?_⟩
    simp only [fork,Bool.not_true,Bool.false_or] at second
    exact second

theorem arms {t : Table.Table m} (tested : Table.check t) :
    (∃ p : Cut.Proof m, Safe (memory m) ∧
      (∀ q, Flow.Entry m q → Cut.covered p q)) ∧ Table.work t ≤ 4096 := by
  obtain ⟨s⟩ := Table.region tested
  exact ⟨⟨lift s,Cut.allIterations (lift s),(lift s).opened⟩,Table.limit tested⟩

-- Classification is over the evidence that actually won, independently
-- of lint status or a proposed certificate.
inductive Route where
  | paths
  | structural (k : Rights.Method)
  | composed
  deriving DecidableEq

def route (r : Alternative.Review m) : Option Route :=
  match (Alternative.output r).answer with
  | .exhausted => some .paths
  | .invariant => match r.other with
    | .absent => none
    | .table t => some (.structural t.method)
    | .symbolic s => some (.structural s.method)
    | .composed _ => some .composed
  | _ => none

theorem allRoutes {meaning} (r : Decision.Review meaning) (fs : List Native.Finding) :
    (Report.render r fs).verdict = .safe ↔
      Decision.ready r ∧ (route r.execution).isSome := by
  rw [show (Report.render r fs).verdict = Decision.verdict r from rfl,Decision.safe]
  unfold Decision.result route
  cases h : (Alternative.output r.execution).answer with
  | invariant =>
    have ok := (Alternative.independent h).2.1
    cases other : r.execution.other <;> simp [other,Alternative.check] at ok ⊢
  | _ => simp

theorem independent {r : Alternative.Review m} {k : Route}
    (selected : route r = some k) :
    Safe (memory m) ∧
    ((k = .paths ∧ r.primary.domain.isSome) ∨
      ((Search.result r.primary).answer = .unresolved ∧ Alternative.check r.other)) := by
  unfold route at selected
  split at selected
  · rename_i yes
    obtain ⟨full,ok⟩ := Alternative.exhausted yes
    cases selected
    refine ⟨ok,.inl ⟨rfl,?_⟩⟩
    cases no : r.primary.domain
    · exact (Search.sampled no full).elim
    · rfl
  · rename_i yes
    obtain ⟨stopped,other,_,ok⟩ := Alternative.independent yes
    exact ⟨ok,.inr ⟨stopped,other⟩⟩
  · contradiction

end Practical.Memory.Methods
