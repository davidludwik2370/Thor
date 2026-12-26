import P3GeneralDebtRelease

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting
open PartC Lifetime Agreement
open Contracts (Kind Demand Promise Component Summary)
set_option autoImplicit false
open Loans

def known (f : Frame) (d : Contracts.Demand) :=
  d.clause.test.all fun t => f.flag.any fun o => o.name == t.name

def active (f : Frame) (d : Contracts.Demand) :=
  d.clause.test.all fun t => f.flag.any fun o => o.name == t.name && o.value == t.positive

theorem named {f d} (ok : known f d) :
    ∀ t, d.clause.test = some t → ∃ o, f.flag = some o ∧ o.name = t.name := by
  intro t which
  cases eq : f.flag <;> simp [known,which,eq] at ok
  exact ⟨_,rfl,ok⟩

theorem selectedGuard {f d} : active f d ↔ matchesGuard f.flag d.clause.test := by
  unfold active matchesGuard
  cases d.clause.test <;> cases f.flag <;> simp

def linearInput (f : Frame) (x : Argument) (d : Contracts.Demand) :=
  x.rows.isEmpty && d.destination.isNone && known f d &&
    available f.before x.path && alone f x && mayPay f x.path &&
      (d.clause.kind == .consume || d.clause.kind == .take) &&
      if active f d then discharged f x.path ||
        (d.clause.kind == .take && f.outputs.any (fun y => moved f x.path y.2.allocation))
      else stays f x.path

theorem linearObligation {f x d} (ok : linearInput f x d) : requirement f x d := by
  simp only [linearInput,Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none,Loans.live,
    Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨flat,slot⟩,flag⟩,liveAt⟩,aloneAt⟩,owner⟩,kinds⟩,action⟩ := ok
  have kept : ¬ matchesGuard f.flag d.clause.test → retains f x.path := by
    intro off
    rw [ite_eq_right (fun enabled => off (selectedGuard.mp enabled))] at action
    exact staysIff.mp action
  refine ⟨by simpa [parts,flat] using liveAt,fun _ => aloneGives flat aloneAt,named flag,?_⟩
  rcases kinds with consume | takeKind
  · rw [consume]
    refine ⟨?_,by simp [flat]⟩
    intro p mem
    have eq : p = x.path := by simpa [parts,flat] using mem
    subst p
    refine ⟨authorizedOwner.mp owner,?_,kept⟩
    intro on
    rw [ite_eq_left (selectedGuard.mpr on)] at action
    exact spent owner (by simpa [consume] using action)
  · rw [takeKind]
    refine ⟨authorizedOwner.mp owner,kept,?_⟩
    rw [slot]
    intro on
    rw [ite_eq_left (selectedGuard.mpr on)] at action
    simp only [Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true] at action
    rcases action with paid | ⟨_,y,mem,hand⟩
    · exact Or.inl (spent owner paid)
    · exact Or.inr ⟨y,mem,handedOn hand⟩


end Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting
