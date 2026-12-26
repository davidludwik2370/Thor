import P3GeneralRowFromFiles

namespace Production.Standard.General.History.Origins.Storage
open Contracts.Rows.Caller Agreement Resolved.Core.Transfer.Lists
set_option autoImplicit false

-- At any actual transfer in any admitted path, identify the destination
-- via source declarations. For indexed ownership the callee may only
-- append at the old length. All earlier owners remain in that list and
-- the incoming ticket expires, even for two equal-length rows.
theorem atTransfer {plans e steps code branch n r names tail w}
    (ok : path plans e steps code = some branch)
    (whereAt : branch.receipt.events.drop n = (r,names)::tail)
    (move : r.op = some (.transfer w)) :
    ∃ a p t dst prev, r.routes = [a] ∧ a.allocation = w ∧ r.site = some p ∧
      w.owner = some t ∧ unique code (destination p a.localSlot) = some dst ∧
      names = [(dst,Flow.successor w t)] ∧
      earlier code n [] branch.receipt.events = some prev ∧
      (subscript code p a.localSlot dst = some none ∨
        ∃ u more rest block s k,
          let xs := prefixOf prev dst
          subscript code p a.localSlot dst = some (some xs.length) ∧
          tail = (u,more)::rest ∧ u.site = some p ∧
          u.op = some (.write block (xs.length*16) 16) ∧
          u.routes = [direct dst block [.item xs.length]] ∧
          r.after = Flow.reissue r.before w.base t ∧ u.before = r.after ∧
          s.heap = r.before ∧ s.rows = xs ∧ k.heap = u.after ∧
          k.rows = xs ++ [Flow.successor w t] ∧
          attempt s w none = some (true,k) ∧ Accepted s w k) := by
  obtain ⟨rt,installedRows⟩ := receiptOf ok
  have named := (oneHistory rt).2.2.2
  have mem : (r,names) ∈ branch.receipt.events :=
    List.mem_of_mem_drop (by rw [whereAt]; exact .head _)
  obtain ⟨a,p,t,dst,route,allocation,site,ticket,key,rfl,_⟩ :=
    mandatoryTransfer (named _ mem) move
  obtain ⟨prev,start,passed⟩ := splitAt installedRows whereAt
  refine ⟨a,p,t,dst,prev,route,allocation,site,ticket,key,rfl,start,?_⟩
  rcases transferStep passed move route site with flat | pushed
  · exact .inl flat.1
  obtain ⟨i,u,more,rest,chosen,head,hit,_⟩ := pushed
  obtain ⟨ticket',block,old,rfl,_,loc,store,via,change,same,write⟩ := installedAt hit
  rw [ticket] at old
  cases old
  obtain ⟨s,k,entry,exit,act,retained⟩ := preserved write
  have before := physicalState entry
  have after := physicalState exit
  exact .inr ⟨u,more,rest,block,s,k,chosen,head,loc,store,via,change,same,
    before.2.1,before.2.2.2,after.2.1,after.2.2.2,act,retained⟩

end Production.Standard.General.History.Origins.Storage
