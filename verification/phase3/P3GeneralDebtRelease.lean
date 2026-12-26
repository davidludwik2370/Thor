import P3GeneralLoanFrame

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting
open PartC Lifetime Agreement
open Contracts (Kind Demand Promise Component Summary)
set_option autoImplicit false
open Loans

def releaseAt (r : Ref) (x : Row) : Bool :=
  match x.op with
  | some (.release w) => decide (sameAllocation w.base r)
  | _ => false

theorem releaseAtIff {r x} : releaseAt r x ↔ released r x := by
  unfold releaseAt released
  cases x.op with
  | none => simp
  | some a => cases a <;> simp

def paidOnce (r : Ref) : List Row → Bool
  | [] => false
  | x::xs => if releaseAt r x then xs.all (fun y => !releaseAt r y) else paidOnce r xs

theorem exactlyOne {r xs} (ok : paidOnce r xs) : once r xs := by
  induction xs with
  | nil => contradiction
  | cons head tail ih =>
    rw [paidOnce] at ok
    split at ok
    · rename_i paid
      refine ⟨[],head,tail,rfl,releaseAtIff.mp paid,by simp,?_⟩
      simpa [← Bool.not_eq_true,releaseAtIff] using ok
    · rename_i no
      obtain ⟨pre,x,rest,eq,paid,left,right⟩ := ih ok
      refine ⟨head::pre,x,rest,by rw [eq,List.cons_append],paid,?_,right⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl | earlier
      · exact fun h => no (releaseAtIff.mpr h)
      · exact left a earlier

def ended (f : Frame) (a : AccessPath) : Bool :=
  f.after.shared.owners.lookup (Production.origin a.allocation.base) != a.epoch

theorem revoked {f a} : ended f a ↔ ¬a.current f.after := by
  simp [ended,AccessPath.current]

def mayPay (f : Frame) (a : AccessPath) : Bool :=
  f.before.shared.owners.lookup (Production.origin a.allocation.base) == a.epoch &&
    Flow.endable f.before a.allocation

theorem authorizedOwner {f a} : mayPay f a ↔ a.release f.before := by
  simp only [mayPay,Bool.and_eq_true,beq_iff_eq,Flow.endableIff]
  rfl

def discharged (f : Frame) (a : AccessPath) :=
  paidOnce a.allocation.base f.body && ended f a

theorem spent {f a} (can : mayPay f a) (ok : discharged f a) : spends f a := by
  simp only [discharged,Bool.and_eq_true,revoked] at ok
  exact ⟨authorizedOwner.mp can,exactlyOne ok.1,ok.2⟩

-- A declaration and an address are insufficient. There must be an
-- actual transfer of the incoming window and an owner at exit.
def moved (f : Frame) (a : AccessPath) (v : Window) :=
  decide (sameAllocation a.allocation.base v.base) && Flow.endable f.after v &&
    ended f a && f.body.any (fun x => match x.op with
      | some (.transfer w) => w == a.allocation
      | _ => false)

theorem handedOn {f a v} (ok : moved f a v) : handoff f a v := by
  simp only [moved,Bool.and_eq_true,decide_eq_true_eq,Flow.endableIff,revoked,List.any_eq_true] at ok
  obtain ⟨⟨⟨same,ready⟩,old⟩,x,mem,yes⟩ := ok
  refine ⟨same,ready.1,old,x,mem,?_⟩
  split at yes <;> try contradiction
  rename_i w op
  rw [op,beq_iff_eq.mp yes]


end Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting
