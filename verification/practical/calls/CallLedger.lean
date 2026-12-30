import CallDispatch
import CleanupWitness

namespace Practical.Calls.Ledger
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open Practical.Cleanup Program Flow History Safety History.SourcePlace.Calls.Replay
set_option autoImplicit false

-- A call in the middle of an activation. Read the arguments from
-- their current places, and reconstruct the entire outstanding ledger
-- from the caller prefix instead of accepting a list of survivors.
structure Site where
  inputs : List Place
  dest : Publication.Path → Place
  rest : Cmd
  fuel : Nat := 64
  copy : Bool := false

def prepare (entry : Heap) (events : Safety.Trace) (q : Config machine) (site : Site) :
    Option (Activation.Input × Resume.Caller) := do
  let store := (show Program.State from q.2).data
  let vs ← site.inputs.mapM (fetch store)
  let ds ← ledger entry [] events
  return (⟨q.1,vs⟩,⟨entry,ds,store,site.dest,site.rest,site.fuel,site.copy⟩)

variable {entry : Heap} {events : Safety.Trace} {q : Config machine} {site : Site}
    {x : Activation.Input} {k : Resume.Caller}

theorem exactEntry (linked : prepare entry events q site = some (x,k)) :
    x.heap = q.1 ∧ k.entry = entry ∧ k.saved = (show Program.State from q.2).data ∧
    site.inputs.mapM (fetch k.saved) = some x.args ∧ ledger entry [] events = some k.pending := by
  simp only [prepare,bind,Option.bind_eq_some_iff] at linked
  obtain ⟨_,args,_,owed,found⟩ := linked
  cases found
  exact ⟨rfl,rfl,rfl,args,owed⟩

-- Follow every binding that survived to the call, including a displaced
-- owner's last name and any new generation issued by relocation.
theorem carried {start : Config machine} (before : Safety.Recorded labels start events q)
    (linked : prepare start.1 events q site = some (x,k))
    {n row names suffix binder w} (atName : events.drop n = (row,names)::suffix)
    (seen : (binder,w) ∈ names)
    {cat u ban target node} (ok : Dispatch.check cat u x k ban) (active : u.active)
    (actual : Targets.Eval u.env u.expr (some target))
    (hit : Graph.find cat target = some node)
    {log t i vs} (ran : Safety.Recorded labels (Activation.start x node.code) log t)
    (done : perform machine t.1 (machine.next t.2 i) = .inl (.returned vs)) :
    Agreement.finish start.1 (events.map Prod.fst) = x.heap ∧
    ∃ c, (Activation.review x node.code).output t vs = some c ∧
    ∀ more last j ys, Safety.Recorded labels (Resume.resume k c) more last →
      perform machine last.1 (machine.next last.2 j) = .inl (.returned ys) →
      ∃ out, (Resume.policy k).output last ys = some out ∧
        ∀ b, Settlement.follow (suffix.map Prod.fst) (origin w.base) = some (.returned b) →
          Spec.Custody.owed c.caller (more.map Prod.fst) (Custody.escaping out) b := by
  obtain ⟨heap,_,_,_,record⟩ := exactEntry linked
  obtain ⟨_,found,_,_,_,_,verified⟩ := Dispatch.selected ok active actual
  cases found.symm.trans hit
  obtain ⟨c,got,_,_,checked⟩ := Resume.resumed verified ran done
  refine ⟨(Agreement.chain (Safety.segment before)).2.trans heap.symm,_,got,?_⟩
  intro more last j ys continued returned
  obtain ⟨out,published,all⟩ := Resume.remaining checked continued returned
  refine ⟨_,published,?_⟩
  intro b alive
  rcases Settlement.binding record atName seen with ⟨_,paid,_⟩|⟨_,same,due⟩
  · cases alive.symm.trans paid
  · cases alive.symm.trans same
    exact all _ (Resume.retained k c due)

end Practical.Calls.Ledger
