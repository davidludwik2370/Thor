import P3GeneralMixedCommands

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- Keep the states as well as the memory events. They identify
-- dynamic call boundaries, including the caller after it resumes.
abbrev Place (p : Program) := Flow.Config (machine p)
abbrev Point (p : Program) := Place p × Flow.Move (machine p)

variable (p : Program)

def projectRow (z : Point p) := row (routes p) z.1 z.2

def positions : Nat → Place p → List (Point p)
  | 0,_ => []
  | n+1,q =>
    match Flow.first (m := machine p) q with
    | .inl _ => []
    | .inr e => (q,e)::positions n e.after

-- Only a successful walk can supply a complete chain. The step
-- counter above does not supply either termination or legal access.
inductive Chain : Place p → List (Point p) → Place p → Prop where
  | nil (q) : Chain q [] q
  | cons {q e zs k} : Flow.Tried (machine p) q e →
      (∀ a, e.access = some a → Vetting.legal q.1 a) →
      Chain e.after zs k → Chain q ((q,e)::zs) k

variable {p} {q k : Place p} {zs : List (Point p)} {n log}

theorem indexedRun (ran : walk p n q = some log) :
    (positions p n q).map (projectRow p) = log.events.map Prod.fst ∧
    ∃ last, Chain p q (positions p n q) last ∧
      Flow.first (m := machine p) last = .inl log.answer.result ∧
      last.1.shared = log.answer.shared := by
  induction n generalizing q log with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    rw [positions]
    cases edge : Flow.first (m := machine p) q with
    | inl stop =>
      rw [edge] at ran
      cases ran
      exact ⟨rfl,q,.nil _,edge,rfl⟩
    | inr e =>
      rw [edge] at ran
      obtain ⟨_,legal,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨more,tail,ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      obtain ⟨same,last,path,done,shared⟩ := ih tail
      simp [guard,failure] at legal
      refine ⟨?_,last,.cons ⟨0,edge⟩ (Flow.passesIff.mp legal.1) path,done,shared⟩
      rw [List.map_cons,same]
      rfl

theorem segment (run : Chain p q zs k) : Segment (routes p) q (zs.map (projectRow p)) k := by
  induction run with
  | nil => exact .done _
  | cons edge legal _ ih => exact .more edge legal ih

theorem divided (run : Chain p q zs k) (i : Nat) :
    ∃ t, Chain p q (zs.take i) t ∧ Chain p t (zs.drop i) k := by
  induction run generalizing i with
  | nil => exact ⟨_,by simp; exact .nil _,by simp; exact .nil _⟩
  | cons edge legal rest ih =>
    cases i with
    | zero => exact ⟨_,.nil _,.cons edge legal rest⟩
    | succ i =>
      obtain ⟨t,left,right⟩ := ih i
      exact ⟨t,.cons edge legal left,right⟩

theorem reached {i : Nat} {script} (chosen : p.plans[i]? = some script) :
    ∃ sites, Vetting.Reach (Flow.fromStarts (machine p) (Flow.Entry (machine p))) (beginAt p script) sites := by
  have entry : Flow.Entry (machine p) (⟨Literal.initial,1⟩,Mode.choose) :=
    ⟨[],[],Flow.emptyInput,rfl⟩
  have chosenStep := pick chosen
  have trace : Segment (routes p) (⟨Literal.initial,1⟩,Mode.choose)
      [row (routes p) (⟨Literal.initial,1⟩,Mode.choose) ⟨none,none,none,beginAt p script⟩]
      (beginAt p script) := .more chosenStep (by intro a no; contradiction) (.done _)
  exact ⟨_,reachable trace (.start entry)⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
