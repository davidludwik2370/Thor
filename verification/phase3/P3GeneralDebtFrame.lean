import P3GeneralDebtResults

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting
open PartC Lifetime Agreement
open Contracts (Kind Demand Promise Component Summary)
set_option autoImplicit false
open Loans

def independentOwners (s : Contracts.Summary) (f : Frame) : Bool :=
  let owners := f.outputs.filter (fun x => s.returns.any fun p => p.result == x.1 && p.origin == .owned)
  decide ((owners.map Prod.snd).map fun p => Production.origin p.allocation.base).Nodup

def matchesInput (f : Frame) (d : Contracts.Demand) : Bool :=
  d.destination.isNone && f.inputs.any fun x =>
    x.component == d.input && (permits f x d || linearInput f x d)

def matchesResult (s : Contracts.Summary) (f : Frame) (p : Contracts.Promise) : Bool :=
  f.outputs.any fun y => y.1 == p.result && (outputOK s f p y.2 || ownedResult s f p y.2)

def complete (s : Contracts.Summary) (f : Frame) : Bool :=
  decide (f.inputs.map Argument.component).Nodup &&
  decide (f.outputs.map Prod.fst).Nodup &&
  f.inputs.all (fun x => s.demands.any fun d => d.input == x.component) &&
  f.outputs.all (fun y => s.returns.any fun p => p.result == y.1) &&
  s.demands.all (matchesInput f) && s.returns.all (matchesResult s f) &&
  decide ((receipts s f).map Pure.Debt.generation).Nodup && independentOwners s f

theorem semantic {s f} (ok : complete s f)
    (ran : connected f.before f.body ∧ finish f.before f.body = f.after ∧ connected f.after f.later)
    (access : authorized (f.body ++ f.later)) : Holds s f := by
  simp only [complete,matchesInput,matchesResult,independentOwners,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,List.all_eq_true,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ins,outs⟩,allIn⟩,allOut⟩,demands⟩,results⟩,onceEach⟩,separate⟩ := ok
  refine ⟨ran,onceEach,access,⟨ins,outs⟩,⟨?_,allOut⟩,?_,?_,separate⟩
  · intro x mem
    obtain ⟨d,member,eq⟩ := allIn x mem
    exact ⟨d,member,Or.inl eq⟩
  · intro d mem
    obtain ⟨x,given,eq,valid⟩ := (demands d mem).2
    exact ⟨x,given,eq,valid.elim permitted linearObligation⟩
  · intro p mem
    obtain ⟨⟨c,y⟩,member,eq,valid⟩ := results p mem
    change c = p.result at eq
    exact ⟨y,eq ▸ member,valid.elim returned publication⟩


end Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting
