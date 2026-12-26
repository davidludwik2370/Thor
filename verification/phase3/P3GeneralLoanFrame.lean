import P3GeneralLoanInputs
import P3GeneralLoanOutputs

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
open PartC Lifetime Agreement
open Contracts (Kind Demand Promise Component Summary)
set_option autoImplicit false

def borrowedResult (p : Contracts.Promise) : Bool :=
  match p.origin with
  | .owned => false
  | .view _ => true

-- Completeness is checked in both directions. An unused formal
-- still has to appear once even if two different formals alias.
def screen (s : Contracts.Summary) (f : Frame) : Bool :=
  decide (f.inputs.map Argument.component).Nodup &&
  decide (f.outputs.map Prod.fst).Nodup &&
  f.inputs.all (fun x => s.demands.any fun d => d.input == x.component) &&
  f.outputs.all (fun y => s.returns.any fun p => p.result == y.1) &&
  s.demands.all (fun d => d.destination.isNone && f.inputs.any fun x =>
    x.component == d.input && permits f x d) &&
  s.returns.all (fun p => borrowedResult p && f.outputs.any fun y =>
    y.1 == p.result && outputOK s f p y.2)

theorem noReceipts {s f} (ok : screen s f) :
    receipts s f = [] ∧
    f.outputs.filter (fun x => s.returns.any fun p => p.result == x.1 && p.origin == .owned) = [] := by
  simp only [screen,Bool.and_eq_true,List.all_eq_true,Option.isNone_iff_eq_none] at ok
  have absent : ∀ c, (s.demands.any fun d => d.destination == some c) = false := by
    intro c
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨d,mem,yes⟩ := List.any_eq_true.mp found
    rw [(ok.1.2 d mem).1] at yes
    contradiction
  have noOwners : ∀ c,
      (s.returns.any fun p => p.result == c && p.origin == .owned) = false := by
    intro c
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨p,mem,yes⟩ := List.any_eq_true.mp found
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    have borrowed := (ok.2 p mem).1
    simp [borrowedResult,yes.2] at borrowed
  simp [receipts,added,noOwners,absent]

-- Execution and path authorization must come from the actual run.
-- All other fields can be derived from the observed configuration.
theorem holds {s f} (ok : screen s f)
    (ran : connected f.before f.body ∧ finish f.before f.body = f.after ∧ connected f.after f.later)
    (access : authorized (f.body ++ f.later)) : Holds s f := by
  obtain ⟨noDebt,views⟩ := noReceipts ok
  simp only [screen,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨ins,outs⟩,allIn⟩,allOut⟩,demands⟩,results⟩ := ok
  refine ⟨ran,by simp [noDebt],access,⟨ins,outs⟩,⟨?_,allOut⟩,?_,?_,?_⟩
  · intro x mem
    obtain ⟨d,member,eq⟩ := allIn x mem
    exact ⟨d,member,Or.inl eq⟩
  · intro d mem
    obtain ⟨x,given,eq,valid⟩ := (demands d mem).2
    exact ⟨x,given,eq,permitted valid⟩
  · intro p mem
    obtain ⟨⟨c,y⟩,member,eq,valid⟩ := (results p mem).2
    change c = p.result at eq
    exact ⟨y,eq ▸ member,returned valid⟩
  · simp [independent,views]


end Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
