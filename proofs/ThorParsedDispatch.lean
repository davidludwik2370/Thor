import ThorParsedInvocation
namespace ThorParsedDispatch
open ThorParsedCalls
open ThorParsedTypes (key)
open ThorFrontApply (Use)
open ThorParsedRegion (start)
open ThorInvokePlan
open ThorInvokeProgram (enterCall invoke prepare)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem destination {ctx es p e u i c}
    (hit : direct ctx es p e u = some (i,c)) :
    let k := ThorFrontApply.next e.1 u
    c.dest = .direct (key es k) ∧ c.site = ThorParsedChecks.location ctx.file ctx.unit i ∧
      row p ctx u.call.pos = some i ∧ args u.call.args = some c.supplied ∧
      ∃ child ∈ es, child.1 = k ∧ ∃ a, start ctx.abi ctx.world es p child = some a ∧
        c.profile = a.header.profile ∧ ∃ q, plan c = some q ∧
        ∀ w xs, marshal w (some q) xs = ThorInvokePlan.bind w c xs := by
  unfold direct at hit
  simp only [Bind.bind,Option.bind_eq_some_iff] at hit
  obtain ⟨j,pos,child,m,a,x,_,_,_,ys,t⟩ := hit
  obtain ⟨eq,q,r,_,good⟩ := executable t
  cases eq
  exact ⟨rfl,rfl,pos,ys,child,List.mem_of_find?_eq_some m,by simpa using List.find?_some m,
    a,x,rfl,q,r,good⟩

theorem callback {p ctx v i c} (hit : indirect p ctx v = some (i,c)) :
    c.dest = .indirect (ThorFrontCallable.shape v.handler) ∧
    c.profile.pureFn = v.handler.pureFn ∧
    c.site = ThorParsedChecks.location ctx.file ctx.unit i ∧
    (∀ k xs, select c.dest (handle (ThorFrontCallable.shape v.handler) k::xs) = some (k,xs)) ∧
    (∀ xs, select c.dest (vacant (ThorFrontCallable.shape v.handler)::xs) = none) := by
  simp only [indirect,Bind.bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,t⟩ := hit
  cases (executable t).1
  exact ⟨rfl,rfl,rfl,fun _ _ => dynamicTarget ..,by simp [select,nilHandle]⟩

theorem nilTrap {c : Call} {t} (empty : c.dest = .indirect t)
    (rt lib ds n m xs w) :
    let vs := vacant t::xs
    let a := ThorHelperProgram.source rt lib
    let b := ThorHelperProgram.target rt lib
    let code := ThorInvokeProgram.compile ThorHelperProgram.emit ds
    let panic := ThorPlaceMemory.fault c.site .panic w
    enterCall a lib ds n (ThorInvokeProgram.source a lib ds n m) c vs w = panic ∧
    invoke b lib code n (ThorInvokeProgram.target b lib code n m) (prepare c) vs w = panic := by
  simp [enterCall,invoke,prepare,empty,select,nilHandle]
end ThorParsedDispatch
