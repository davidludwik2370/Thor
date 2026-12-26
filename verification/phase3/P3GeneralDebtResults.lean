import P3GeneralDebtInputs
import P3GeneralRowAccounts

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting
open PartC Lifetime Agreement
open Contracts (Kind Demand Promise Component Summary)
set_option autoImplicit false
open Loans

def givenBack (f : Frame) (y : AccessPath) (d : Contracts.Demand) :=
  d.clause.kind == .take && d.destination.isNone && active f d &&
    f.inputs.any fun x => x.component == d.input && moved f x.path y.allocation

def ownedResult (s : Contracts.Summary) (f : Frame) (p : Contracts.Promise) (y : AccessPath) :=
  p.origin == .owned && available f.after y && Flow.endable f.after y.allocation &&
    (decide (y.allocation.base.generation ≥ f.before.next) || s.demands.any (givenBack f y))

theorem publication {s f p y} (ok : ownedResult s f p y) : promised s f p y := by
  simp only [ownedResult,Bool.and_eq_true,beq_iff_eq,Loans.live,Flow.endableIff,
    Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  obtain ⟨⟨⟨origin,liveAt⟩,ready⟩,created⟩ := ok
  refine ⟨liveAt.1,liveAt.2,?_⟩
  rw [origin]
  refine ⟨ready.1,?_⟩
  rcases created with later | ⟨d,mem,delivered⟩
  · exact Or.inl ⟨later,ready.1⟩
  · simp only [givenBack,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none,
      selectedGuard,List.any_eq_true] at delivered
    obtain ⟨⟨⟨k,slot⟩,on⟩,x,used,same,transfer⟩ := delivered
    exact Or.inr ⟨d,mem,k,slot,on,x,used,same,handedOn transfer⟩

-- The flat call path can end or transfer a receipt. A relocation
-- needs its fresh successor from the operation that allocated it.
-- Missing that information cannot settle the debt.
def close : Pure.Ledger → List Row → Option Pure.Ledger
  | ds,[] => some ds
  | ds,r::rs =>
    match r.op with
    | some (.release w) | some (.transfer w) => close (Pure.step ds (.release w)) rs
    | some (.relocate old) => do
      let fresh ← Origins.issued r
      close (Pure.step ds (.grow old fresh)) rs
    | _ => close ds rs

theorem followed {ds rs debts} (ok : close ds rs = some debts) :
    Agreement.Caller ds rs debts := by
  induction rs generalizing ds with
  | nil => cases ok; exact .done _
  | cons x xs ih =>
    rw [close] at ok
    cases op : x.op with
    | none =>
      rw [op] at ok
      exact .more (by simp [onward,op]) (ih ok)
    | some a =>
      rw [op] at ok
      cases a <;> try exact .more (by simp [onward,op]) (ih ok)
      obtain ⟨v,issued,tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,generation,owner⟩ := Origins.issuedOwner issued
      refine .more ?_ (ih tail)
      unfold onward
      rw [op]
      exact ⟨v,generation,owner,rfl⟩

theorem paid {s f} (ok : close (receipts s f) f.later = some []) :
    accounts s f [] := ⟨[],followed ok,by simp [Pure.settled]⟩


end Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting
