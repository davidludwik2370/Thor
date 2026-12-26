import P3GeneralRowReached

/- Recover the descriptor at a bare caller variable. In this profile
   it is an inline local, not an extra heap object. Every other local
   is framed. Heap projections refer to the actual event endpoints. -/
namespace Production.Standard.General.History.Origins.Storage.Source
open PartC (Site)
open Contracts.Rows Resolved.Core.Transfer.Lists
set_option autoImplicit false

def atLocal (dst : Site) : Descriptor.Place := (localAt dst,[])

structure SlotResult (x : Instance) (w : Window) (dst : Site) (s k : State) : Prop where
  checked : Contracts.Rows.Checked x.proc x.branch x.demand
  flag : x.branch.value = some true
  taken : x.demand.active (outcome x.branch)
  applied : Accepted s w k
  reads : ∀ frame : Descriptor.Store,
    Descriptor.read s.heap (Descriptor.put frame (atLocal dst) s) (atLocal dst) = some s ∧
    Descriptor.read k.heap (Descriptor.put frame (atLocal dst) k) (atLocal dst) = some k ∧
    ∀ other, other ≠ atLocal dst → Descriptor.put frame (atLocal dst) k other = frame other

theorem returned {hs app site src dst w x s k}
    (valid : ∀ h ∈ (hs : Caller.Helpers), audit h.2 = some [])
    (call : choose hs app site src dst w = some x)
    (loaded : s.valid) (incoming : Incoming s.heap s.outer s.rows w)
    (allow : Allowed s none) (run : attempt s w none = some (true,k)) :
    SlotResult x w dst s k := by
  obtain ⟨h,mem,one⟩ := chose call
  obtain ⟨proc,decl,target,_,pair,exitsAt,member,events,value⟩ := bound one
  rw [← proc] at decl pair exitsAt
  have good : Contracts.Rows.Checked x.proc x.branch x.demand :=
    ⟨by rw [proc]; exact valid h mem,decl,app.paths,exitsAt,member⟩
  have active : Resolved.Core.Transfer.Lists.Sequence x.receiver.binder w s (x.branch.actions x.demand.input.binder) k := by
    have actions : x.branch.actions x.demand.input.binder =
        [.append x.receiver.binder true] := by simp [Contracts.Rows.Path.actions,events]
    rw [actions]
    exact .next allow run (.nil _)
  have taken : Accepted s w k := transition loaded incoming allow run
  have fact := Descriptor.returned good pair target
    (Descriptor.reread (fun _ => none) (atLocal dst) loaded) loaded incoming active
  refine ⟨good,value,?_,taken,?_⟩
  · have agree := fact.2.2
    split at agree
    · assumption
    · exact False.elim (taken.2.2.2.2.1 agree.2.2)
  intro frame
  exact ⟨Descriptor.reread _ _ loaded,Descriptor.reread _ _ taken.1,
    (Descriptor.frame ..).2⟩

theorem written {hs app site src dst w x r u block xs next}
    (valid : ∀ h ∈ (hs : Caller.Helpers), audit h.2 = some [])
    (call : choose hs app site src dst w = some x)
    (done : placed r u block w xs next = some ()) :
    ∃ s k : State, s.heap = r.before ∧ s.outer = some block ∧ s.rows = xs ∧
      k.heap = u.after ∧ k.outer = some block ∧ k.rows = xs ++ [next] ∧
      SlotResult x w dst s k := by
  obtain ⟨s,entry,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨k,exit,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,good,hit⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard,failure] at good hit
  have proof := admissible good
  obtain ⟨ready,pre,old,prior⟩ := physicalState entry
  obtain ⟨_,post,same,now⟩ := physicalState exit
  exact ⟨s,k,pre,old,prior,post,same,now,returned valid call ready proof.1 proof.2 (exactStep hit)⟩

end Production.Standard.General.History.Origins.Storage.Source
