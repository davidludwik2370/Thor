import StorageResize

namespace Practical.Storage
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Practical.Own
open Production.Standard.General.Resolved.Core.Transfer.Lists
open Production.Standard.General.History.SourcePlace.Calls.Rows
open Production.Standard.General.History.Origins.Storage
set_option autoImplicit false

def observe (h : Heap) (a : AccessPath) : Branch := ⟨.next,0,[],⟨h,a⟩⟩

-- Require a concrete use. A key missing from the supplied family has no
-- safety evidence even if all of its (zero) slots were approved.
def permitsBranch (es : List Branch) (k : Key) (split : Key → Facts → Facts → Bool) :=
  (∃ e ∈ es, e.key = k) ∧ accepted (summarize es allow split k)

theorem branch_iff {es : List Branch} {k : Key} (split)
    (represented : ∃ e ∈ es, e.key = k)
    (shape : ∀ e ∈ es, e.key = k → Fits e.state.heap e.state.access) :
    permitsBranch es k split ↔ ∀ e ∈ es, e.key = k → active e.state.heap e.state.access := by
  refine ⟨?_,fun passed => ⟨represented,all_current split passed⟩⟩
  rintro ⟨_,ok⟩ e mem rfl
  obtain ⟨cur,v,seen⟩ := required mem ok
  exact ⟨cur,v,seen,shape e mem rfl v seen⟩

theorem active_read {h a} (valid : active h a) (split) :
    permitsBranch [observe h a] (observe h a).key split ∧
      ∀ i n, i+n ≤ a.allocation.size → a.read h i n := by
  have check : permitsBranch [observe h a] (observe h a).key split :=
    ⟨⟨_,List.mem_singleton_self _,rfl⟩,all_current split (by
      intro e mem _
      cases List.mem_singleton.mp mem
      exact valid)⟩
  exact ⟨check,fun i n bound => read (e := observe h a) (List.mem_singleton_self _)
    (present_fit valid.2) bound check.2⟩

theorem resize_choice {h k : Heap} {a : AccessPath} {old : Window} {v need ok next out}
    (back : Space.Backed h (some old) v) (step : Space.Reserve h (some old) v need ok k next out)
    (same : sameAllocation old.base a.allocation.base) (was : active h a) (split) :
    permitsBranch [observe h a,observe k a] (observe h a).key split ↔
      ok = false ∨ need ≤ v.bits.length := by
  obtain ⟨fit,eq,_⟩ := old_view back step same was
  constructor
  · intro passed
    exact eq.mp (live_iff.mpr (required (es := [observe h a,observe k a])
      (e := observe k a) (by simp) passed.2))
  · intro kept
    obtain ⟨cur,v,found⟩ := live_iff.mp (eq.mpr kept)
    refine ⟨⟨_,List.mem_cons_self,rfl⟩,all_current split ?_⟩
    intro e mem _
    rcases List.mem_cons.mp mem with rfl|mem
    · exact was
    · cases List.mem_singleton.mp mem
      exact ⟨cur,v,found,fit v found⟩

theorem paired_read {h k : Heap} {a b : AccessPath} (left : active h a)
    (right : active k b) (split) :
    permitsBranch [observe h a,observe k b] (observe h a).key split := by
  refine ⟨⟨_,List.mem_cons_self,rfl⟩,all_current split ?_⟩
  intro e mem _
  rcases List.mem_cons.mp mem with rfl|mem
  · exact left
  · cases List.mem_singleton.mp mem
    exact right

-- The replay supplies the destination, old and new windows and the
-- list of payloads. Do not assume a selected index or a post-state map.
theorem source_growth {j n : Nat} {w p i scan depth steps program reports code branch r names tail old}
    (files : Growth.replayFiles w p i scan depth steps = some (program,reports))
    (plan : program.plans[j]? = some code) (result : reports[j]? = some branch)
    (row : branch.receipt.events.drop n = (r,names)::tail)
    (move : r.op = some (.relocate old)) (split) :
    ∃ prior dst fresh, earlier code n [] branch.receipt.events = some prior ∧
      r.routes = [History.Origins.direct dst old []] ∧ History.Origins.issued r = some fresh ∧
      (∀ a : AccessPath, sameAllocation old.base a.allocation.base →
        ∀ es, observe r.after a ∈ es →
          ¬permitsBranch es (observe r.after a).key split) ∧
      ∀ (ix : Nat) payload, (prefixOf prior dst)[ix]? = some payload →
        readAt r.after dst old ix payload = none ∧
        ∃ a, readAt r.before dst old ix payload = some a ∧
          readAt r.after dst fresh ix payload = some a ∧
          permitsBranch [observe r.before a,observe r.after a] (observe r.before a).key split ∧
          a.read r.after 0 payload.size ∧ ¬a.release r.after := by
  obtain ⟨prior,dst,_,fresh,_,_,past,routes,_,_,issued,resize⟩ :=
    Growth.fromFiles files plan result row move
  refine ⟨prior,dst,fresh,past,routes,issued,?_,?_⟩
  · intro a same es mem permit
    exact deny_expired mem (resize.expired _ same) allow split permit.2
  intro ix payload found
  obtain ⟨a,left,_,_,_,cur,base,len,borrow,_,first⟩ := obtained resize.before found dst
  obtain ⟨b,right,_,_,_,after,_,_,_,_,second⟩ := obtained resize.after found dst
  cases first.trans second.symm
  obtain ⟨owner,other⟩ := resize.before.owned payload (List.mem_of_getElem? found)
  obtain ⟨_,_,seen,_⟩ := Space.frame owner other resize.action
  obtain ⟨v,lookup,length⟩ := owner.1.2.2.2
  have fits : a.allocation.base.offset + a.allocation.size ≤ v.bits.length := by
    rw [base,len,owner.1.1,length,Nat.zero_add]; exact Nat.le_refl _
  have beforeGood : active r.before a :=
    ⟨cur,v,by rw [base,root_eq owner.1];exact lookup,fits⟩
  have afterGood : active r.after a :=
    ⟨after,v,by rw [base,root_eq owner.1];exact seen.trans lookup,fits⟩
  refine ⟨(relocated resize dst found).1,a,left,right,
    paired_read beforeGood afterGood split,(active_read afterGood split).2 0 _ (by simp [len]),?_⟩
  rintro ⟨_,⟨_,_,⟨_,token,_⟩,_⟩,_⟩
  rw [borrow] at token
  contradiction

end Practical.Storage
