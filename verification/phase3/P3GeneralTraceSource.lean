import P3GeneralTraceDuties
import P3GeneralRowReplay

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Resolved General.Reference
set_option autoImplicit false

variable {host req pkg fuel report sample}

-- Follow this call's *particular* unit back through the original
-- elaboration. Another procedure with the same ABI will not do.
theorem elaborated (got : fromSource host req = some pkg)
    (ran : review pkg fuel = some report) (inside : sample ∈ report.frames) :
    ∃ files raw hs env, ∃ (i : Nat) (pair : Core.Decl × Nat), ∃ f,
      Surface.elaborate host req = some (files,pkg.root) ∧
      Surface.table host req = some raw ∧
      Surface.callingConvention host.host raw = some hs ∧
      Surface.Ownership.link hs files = some env ∧
      (∀ g ∈ env, Contracts.verify env g.2 = .ok ()) ∧
      files.flatten.zipIdx[i]? = some pair ∧ pkg.units[i]? = some sample.unit ∧
      env.lookup (toString pair.2) = some f ∧
      pair.1.head.key = sample.site.declaration ∧ f.func.head.decl = sample.site.declaration.1 ∧
      profile pair.1 f.func.head = some sample.unit.sig ∧
      liftTree pair.1.body = some sample.unit.term ∧ f.contract = sample.unit.summary := by
  obtain ⟨files,hs,env,raw,src,_,table,conv,link,ok,all⟩ := selected got
  obtain ⟨member,target,_⟩ := observedCall ran inside
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨pair,decl,unit⟩ := Option.bind_eq_some_iff.mp ((Origins.position all).2 i |>.trans atIndex)
  obtain ⟨f,hit,rest⟩ := Option.bind_eq_some_iff.mp unit
  obtain ⟨d,sig,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨body,tree,rest⟩ := Option.bind_eq_some_iff.mp rest
  have same := key sig
  have equal : UnitDef.mk d body f.contract = sample.unit := Option.some.inj rest
  rw [← equal] at target ⊢
  exact ⟨files,raw,hs,env,i,pair,f,src,table,conv,link,ok,decl,atIndex.trans (congrArg some equal.symm),
    hit,same.1.symm.trans target,same.2.1.symm.trans (congrArg Prod.fst target),sig,tree,rfl⟩

-- Moreover no call in the trace can be silently omitted. In
-- particular visits with the same declaration occupy different
-- positions even if both produce the same result.
theorem everyPosition (ran : review pkg fuel = some report) :
    ∃ zs, walk (project pkg) fuel (beginAt pkg) = some (zs,report.receipt.answer) ∧
      (calls pkg zs).length = report.frames.length ∧
      ∀ i ∈ calls pkg zs, ∃ frame ∈ report.frames, measure pkg zs i = some frame := by
  obtain ⟨_,_,zs,walked,matched⟩ := reviewed ran
  refine ⟨zs,walked,by simpa using congrArg List.length matched,?_⟩
  intro i mem
  have hit := List.mem_map_of_mem (f := measure pkg zs) mem
  rw [matched] at hit
  obtain ⟨s,found,eq⟩ := List.mem_map.mp hit
  exact ⟨s,found,eq.symm⟩

end Production.Standard.General.History.SourcePlace.Calls.Replay
