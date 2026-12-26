import P3GeneralLoanEvents

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
open PartC Lifetime Agreement
open Contracts (Kind Demand Promise Component Summary)
set_option autoImplicit false

def stays (f : Frame) (a : AccessPath) : Bool :=
  f.body.all (fun x => !cut a.allocation.base x) && available f.after a

theorem staysIff {f a} : stays f a ↔ retains f a := by
  simp [stays,retains,preserved,live,← Bool.not_eq_true,cutIff]

def untouched (f : Frame) (a : AccessPath) : Bool :=
  f.body.all fun x => !affects x || x.routes.all (fun u => !via a.localSlot u)

theorem untouchedIff {f a} : untouched f a ↔ unchangedThrough f.body a := by
  simp [untouched,unchangedThrough,← Bool.not_eq_true,viaIff,affectsIff]
  constructor
  · intro ok row mem effect
    exact (ok row mem).resolve_left (not_not_intro effect)
  · intro ok row mem
    by_cases effect : modifies row
    · exact Or.inr (ok row mem effect)
    · exact Or.inl effect

def alone (f : Frame) (x : Argument) : Bool :=
  f.inputs.all fun y => y.component == x.component ||
    (parts y).all fun b => decide (¬sameAllocation x.path.allocation.base b.allocation.base)

theorem aloneGives {f x} (flat : x.rows = []) (ok : alone f x) :
    disjoint f.inputs x ∧ independent (parts x) := by
  refine ⟨?_,by simp [independent,parts,flat]⟩
  intro y mem different a first b second
  have h := List.all_eq_true.mp ok y mem
  simp only [Bool.or_eq_true,beq_iff_eq,different,false_or,List.all_eq_true,decide_eq_true_eq] at h
  have eq : a = x.path := by simpa [parts,flat] using first
  rw [eq]
  exact h _ second

def permits (f : Frame) (x : Argument) (d : Contracts.Demand) : Bool :=
  x.rows.isEmpty && d.clause.test.isNone && available f.before x.path &&
    stays f x.path && match d.clause.kind with
    | .read => untouched f x.path
    | .write => x.path.allocation.mutable
    | .exclusive => x.path.allocation.mutable && alone f x &&
        decide (∀ t ∈ f.before.shared.loans, ¬sameAllocation t.1 x.path.allocation.base) &&
        decide (∀ t ∈ f.before.shared.pins, ¬sameAllocation t.1 x.path.allocation.base)
    | _ => false

theorem permitted {f x d} (ok : permits f x d) : requirement f x d := by
  unfold permits at ok
  simp only [Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none,live,staysIff] at ok
  obtain ⟨⟨⟨⟨flat,unconditional⟩,present⟩,kept⟩,mode⟩ := ok
  unfold requirement
  simp only [parts,flat,List.mem_singleton,forall_eq,unconditional]
  cases kind : d.clause.kind <;> rw [kind] at mode <;> try contradiction
  · exact ⟨present,by simp [Contracts.Kind.linear],by simp,kept,untouchedIff.mp mode⟩
  · exact ⟨present,by simp [Contracts.Kind.linear],by simp,kept,mode⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at mode
    exact ⟨present,fun _ => by simpa [parts,flat] using aloneGives flat mode.1.1.2,
      by simp,kept,mode.1.1.1,mode.1.2,mode.2⟩


end Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
