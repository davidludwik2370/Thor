import P3GeneralTraceRelocation

namespace Production.Standard.General.History.SourcePlace.Calls.Rows
open PartC Control Lifetime Resolved.Core Resolved.Core.Transfer.Lists Origins.Storage Origins.Storage.Growth
set_option autoImplicit false

open Contracts.Rows.Caller

variable {j n : Nat} {w p i scan depth steps program reports code branch r names tail}

-- At the write, recover the stored row using the transferred
-- authority, the selected destination and the actual post-store heap.
theorem afterStore {payload} (files : replayFiles w p i scan depth steps = some (program,reports))
    (plan : program.plans[j]? = some code) (result : reports[j]? = some branch)
    (row : branch.receipt.events.drop n = (r,names)::tail)
    (move : r.op = some (.transfer payload)) :
    ∃ a site t dst prior,
      r.routes = [a] ∧ a.allocation = payload ∧ r.site = some site ∧
      payload.owner = some t ∧ names = [(dst,Flow.successor payload t)] ∧
      Origins.Storage.earlier code n [] branch.receipt.events = some prior ∧
      (subscript code site a.localSlot dst = some none ∨
        ∃ u more rest block,
          let ix := (prefixOf prior dst).length
          subscript code site a.localSlot dst = some (some ix) ∧
          tail = (u,more)::rest ∧ u.op = some (.write block (ix*16) 16) ∧
          u.routes = [Origins.direct dst block [.item ix]] ∧
          (∃ b, readAt u.after dst block ix (Flow.successor payload t) = some b ∧
            b.path = [.backing,.item ix,.backing] ∧ b.epoch = some (t+1) ∧
            b.current u.after ∧ b.allocation.base = payload.base ∧
            b.allocation.owner = none)) := by
  obtain ⟨a,site,t,dst,prior,via,owner,pos,ticket,link,found,output⟩ :=
    Source.delivered (sourceHistory files).1 plan result row move
  refine ⟨a,site,t,dst,prior,via,owner,pos,ticket,link,found,?_⟩
  rcases output with direct | indexed
  · exact .inl direct
  obtain ⟨app,x,u,more,rest,block,s,k,idx,_,_,_,log,write,route,_,_,_,post,outer,items,success⟩ := indexed
  have live := success.applied.1
  unfold Transfer.Lists.State.valid at live
  rw [post,outer,items] at live
  let xs := prefixOf prior dst
  have atIndex : (xs ++ [Flow.successor payload t])[xs.length]? = some (Flow.successor payload t) := by
    simp
  obtain ⟨b,read,_,path,epoch,present,base,_,borrow,_⟩ := obtained live atIndex dst
  exact .inr ⟨u,more,rest,block,idx,log,write,route,b,read,path,epoch,present,base,borrow⟩

-- For every live index in a source-selected resize, the same
-- payload and lexical path remain accessible at the new location.
theorem afterGrowth {old} (files : replayFiles w p i scan depth steps = some (program,reports))
    (plan : program.plans[j]? = some code) (result : reports[j]? = some branch)
    (row : branch.receipt.events.drop n = (r,names)::tail)
    (move : r.op = some (.relocate old)) :
    ∃ prior dst fresh, Origins.Storage.earlier code n [] branch.receipt.events = some prior ∧
      r.routes = [Origins.direct dst old []] ∧ Origins.issued r = some fresh ∧
      ∀ (ix : Nat) payload, (prefixOf prior dst)[ix]? = some payload →
        readAt r.after dst old ix payload = none ∧
        ∃ a, readAt r.before dst old ix payload = some a ∧
          readAt r.after dst fresh ix payload = some a ∧ a.current r.after ∧
          a.allocation.base = payload.base ∧ a.epoch = payload.owner ∧
          a.allocation.owner = none ∧ a.path = [.backing,.item ix,.backing] := by
  obtain ⟨prior,dst,site,fresh,v,out,earlier,route,_,_,created,resize⟩ :=
    Origins.Storage.Growth.fromFiles files plan result row move
  refine ⟨prior,dst,fresh,earlier,route,created,?_⟩
  intro ix payload member
  obtain ⟨gone,a,b,oldAccess,newAccess,rfl,facts⟩ := relocated resize dst member
  exact ⟨gone,a,oldAccess,newAccess,facts⟩

end Production.Standard.General.History.SourcePlace.Calls.Rows
