import P3GeneralRowDescriptorResult

namespace Production.Standard.General.History.Origins.Storage.Source
open Contracts.Rows.Caller
set_option autoImplicit false

-- No caller-supplied formals, pointer, list contents, argument heap,
-- event projection, branch flag or ownership inventory.
theorem delivered {j : Nat} {w p i scan depth steps program reports code branch n r names tail payload}
    (files : fromSource w p i scan depth steps = some (program,reports))
    (plan : program.plans[j]? = some code) (result : reports[j]? = some branch)
    (row : branch.receipt.events.drop n = (r,names)::tail)
    (move : r.op = some (.transfer payload)) :
    ∃ a site t dst prior,
      r.routes = [a] ∧ a.allocation = payload ∧ r.site = some site ∧
      payload.owner = some t ∧ names = [(dst,Flow.successor payload t)] ∧
      earlier code n [] branch.receipt.events = some prior ∧
      (subscript code site a.localSlot dst = some none ∨
        ∃ app x u more rest block, ∃ s k : Resolved.Core.Transfer.Lists.State,
          let xs := prefixOf prior dst
          subscript code site a.localSlot dst = some (some xs.length) ∧
          app ∈ calls depth program.body ∧
          visits site a.localSlot.declared.1 dst xs.length code = [app.atCall] ∧
          choose program.helpers app site a.localSlot.declared.1 dst payload = some x ∧
          tail = (u,more)::rest ∧ u.op = some (.write block (xs.length*16) 16) ∧
          u.routes = [direct dst block [.item xs.length]] ∧
          s.heap = r.before ∧ s.outer = some block ∧ s.rows = xs ∧
          k.heap = u.after ∧ k.outer = some block ∧ k.rows = xs ++ [Flow.successor payload t] ∧
          SlotResult x payload dst s k) := by
  obtain ⟨read,_,_,mapped⟩ := coverage files
  obtain ⟨_,_,_,_,valid⟩ := selected read
  have pos := mapped j
  rw [plan,result] at pos
  have checked : check program depth steps code = some branch := pos
  obtain ⟨rt,each⟩ := everyEntry checked
  obtain ⟨a,site,t,dst,prev,route,allocation,atSite,ticket,_,same,upTo,kind⟩ :=
    atTransfer rt row move
  subst names
  refine ⟨a,site,t,dst,prev,route,allocation,atSite,ticket,rfl,upTo,?_⟩
  rcases kind with flat | placed
  · exact .inl flat
  obtain ⟨u,more,rest,block,s,k,index,follow,_,store,exactRoute,_⟩ := placed
  obtain ⟨links,found⟩ := each (r,[(dst,Flow.successor payload t)])
    (List.mem_of_mem_drop (by rw [row]; exact .head _))
  obtain ⟨app,x,_,_,loc,call⟩ := linked found move route atSite index
  obtain ⟨inBody,seen,_⟩ := uniqueCall loc
  obtain ⟨preceding,cut,scanRest⟩ := splitAt (receiptOf rt).2 row
  -- Both the physical placement and the helper must use this prefix.
  have uniquePrev : preceding = prev := by
    exact Option.some.inj (cut.symm.trans upTo)
  subst preceding
  rcases transferStep scanRest move route atSite with directCase | insertion
  · simp [index] at directCase
  obtain ⟨idx,v,more',rest',chosen,head,hit,_⟩ := insertion
  rw [index] at chosen
  cases chosen
  rw [follow] at head
  cases head
  obtain ⟨_,back,_,_,_,_,whereTo,_,_,_,ok⟩ := installedAt hit
  rw [store] at whereTo
  cases whereTo
  obtain ⟨before,after,res⟩ := written valid call ok
  exact .inr ⟨app,x,u,more,rest,block,before,after,index,inBody,seen,call,
    follow,store,exactRoute,res⟩

end Production.Standard.General.History.Origins.Storage.Source
