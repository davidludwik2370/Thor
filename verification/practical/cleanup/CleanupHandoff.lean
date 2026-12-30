import CleanupCustody
import CleanupRows
import P3GeneralDebtResults

namespace Practical.Cleanup.Handoff
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Agreement Lifetime Spec.Custody
open History.SourcePlace.Calls.Replay
open Contracts (Demand Promise Component Summary Condition)
set_option autoImplicit false

-- A guard copied out of a result slot must still be the same dynamic
-- outcome. Matching only the status bit could select the wrong owner.
def selected (actual observed : Outcome) (test : Condition) :=
  actual == observed && observed.name == test.name && observed.value == test.positive

theorem sameResult {a b t} (yes : selected a b t) : evidence a b t := by
  simp only [selected,Bool.and_eq_true,beq_iff_eq] at yes
  exact ⟨yes.1.1,b,rfl,yes.1.2,yes.2⟩

-- Look up the recorded frame members, including the final descriptor.
-- The right binder alone does not justify a substituted inventory.
def contains (f : Frame) (a : Argument) :=
  f.inputs.any fun b => b.component == a.component && b.path == a.path &&
    b.rows == a.rows && b.contents == a.contents && b.finalContents == a.finalContents

theorem member {f a} (ok : contains f a) : a ∈ f.inputs := by
  simp only [contains,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨c,path,rs,xs,ys⟩,mem,⟨⟨⟨hc,hp⟩,hr⟩,hx⟩,hy⟩ := ok
  cases a
  simp at hc hp hr hx hy
  subst_vars
  exact mem

def table (f : Frame) (dst : Argument) :=
  guardList dst.finalContents && dst.finalContents.all (Flow.endable f.after)
where
  guardList (ws : List Window) := decide (Rows.ids ws).Nodup

def add (f : Frame) (x dst : Argument) (d : Contracts.Demand) :=
  (contains f x && contains f dst && table f dst) && d.clause.kind == .take && x.component == d.input && d.destination == some dst.component &&
  Accounting.known f d &&
  if Accounting.active f d then
    (dst.finalContents[dst.contents.length]?).any fun w =>
      Accounting.moved f x.path w && dst.finalContents == dst.contents ++ [w]
  else dst.contents == dst.finalContents && Loans.stays f x.path

theorem installed {f x dst d} (ok : add f x dst d) :
    x ∈ f.inputs ∧ dst ∈ f.inputs ∧ (Rows.ids dst.finalContents).Nodup ∧
    (∀ w ∈ dst.finalContents, Authority.CanEnd f.after w) ∧
    d.clause.kind = .take ∧ x.component = d.input ∧ d.destination = some dst.component ∧
    (∀ t, d.clause.test = some t → ∃ o, f.flag = some o ∧ o.name = t.name) ∧
    install f x dst (matchesGuard f.flag d.clause.test) := by
  simp only [add,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨inX,inD⟩,finalTable⟩,kind⟩,src⟩,tgt⟩,guarded⟩,branch⟩ := ok
  simp only [table,table.guardList,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Flow.endableIff] at finalTable
  refine ⟨member inX,member inD,finalTable.1,finalTable.2,kind,src,tgt,Accounting.named guarded,?_,?_⟩
  · intro enabled
    rw [ite_eq_left (Accounting.selectedGuard.mpr enabled)] at branch
    cases found : dst.finalContents[dst.contents.length]? with
    | none => rw [found] at branch; contradiction
    | some w =>
      rw [found] at branch
      have pair : Accounting.moved f x.path w && _ := branch
      obtain ⟨move,more⟩ := Bool.and_eq_true_iff.mp pair
      exact ⟨w,Accounting.handedOn move,by simp [edit,guard,beq_iff_eq.mp more]⟩
  · intro off
    rw [ite_eq_right (fun enabled => off (Accounting.selectedGuard.mp enabled))] at branch
    obtain ⟨eq,stay⟩ := Bool.and_eq_true_iff.mp branch
    exact ⟨beq_iff_eq.mp eq,Loans.staysIff.mp stay⟩

-- Check the matched returned path and all retained caller titles.
-- Impure procedures may reissue a taken input. Pure functions must use
-- Publication.validOwner, which always requires an internal allocation.
def eligible (s : Contracts.Summary) (f : Frame) (p : Contracts.Promise) (a : AccessPath)
    (kept : List Window) :=
  decide ((receipts s f).map Pure.Debt.generation).Nodup &&
  decide (Rows.ids kept).Nodup && s.returns.contains p && f.outputs.any (fun x => x.1 == p.result && x.2 == a) &&
  Accounting.ownedResult s f p a && kept.all (fun w =>
    Flow.endable f.after w && !decide (sameAllocation w.base a.allocation.base))

theorem owned {s f p a kept} (ok : eligible s f p a kept) :
    ((receipts s f).map Pure.Debt.generation).Nodup ∧ (Rows.ids kept).Nodup ∧
    (p.result,a) ∈ f.outputs ∧ promised s f p a ∧ p.origin = .owned ∧
    Authority.CanEnd f.after a.allocation ∧
    ∀ w ∈ kept, Authority.CanEnd f.after w ∧ ¬sameAllocation w.base a.allocation.base := by
  simp only [eligible,decide_eq_true_eq,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,List.all_eq_true,
    Flow.endableIff,Bool.not_eq_true',decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨⟨disjoint,unique⟩,_⟩,⟨c,b⟩,mem,rfl,rfl⟩,owner⟩,keep⟩ := ok
  have proof := Accounting.publication owner
  simp only [Accounting.ownedResult,Bool.and_eq_true,beq_iff_eq,Flow.endableIff] at owner
  exact ⟨disjoint,unique,mem,proof,owner.1.1.1,owner.1.2,keep⟩

end Practical.Cleanup.Handoff
