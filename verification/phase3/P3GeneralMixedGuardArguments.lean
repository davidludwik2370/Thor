import P3GeneralMixedGuardBinding

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- The actual Boolean is read at the call, either from a literal or
-- from a previously established result in that call's environment.
-- In particular the callee's future return cannot supply this input.
theorem parsedFlag {scope spec f ts arg} (parsed : parseOperand scope spec f ts = some arg)
    (flag : arg.storage = none) :
    ∃ token, ts = [token] ∧ Replay.tag f.param.type = some 1 ∧
      spec.demands.filter (fun d => d.input.binder == f.binder) = [] ∧
      ((∃ b, Caller.flag scope token = some (.const b) ∧ arg = .literal b) ∨
       (∃ k, Caller.flag scope token = some (.value k) ∧ arg = .bound k)) := by
  unfold parseOperand at parsed
  split at parsed <;> try contradiction
  rename_i token
  dsimp only at parsed
  split at parsed
  · rename_i ty
    obtain ⟨_,clear,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨value,atSite,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    refine ⟨token,rfl,ty,by simpa [guard,failure] using clear,?_⟩
    cases value with
    | const b => cases parsed; exact .inl ⟨b,atSite,rfl⟩
    | value k => cases parsed; exact .inr ⟨k,atSite,rfl⟩
  · split at parsed <;> try contradiction
    obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    cases parsed
    cases flag
  · contradiction

theorem flagFromSource {lib scope terms output key call s n nextState}
    (parsed : invokeAt lib scope terms output key = some call)
    (started : enter s n call = some nextState) :
    ∃ name group u spec facts vs, terms = [name,group] ∧
      lib.declarations.lookup name.text = some u ∧ u.summary = some spec ∧
      s.plan.saved.lookup call.site = some facts ∧
      nextState.current = .call u.sig.head.key call.site vs ∧
      ∀ i : Nat, ∀ arg, call.args[i]? = some arg → arg.storage = none →
        ∃ f token b, u.sig.head.inputs[i]? = some f ∧
          (Standard.Calls.arguments group.body)[i]? = some [token] ∧
          Replay.tag f.param.type = some 1 ∧ vs[i]? = some (.flag b) ∧
          (Caller.flag scope token = some (.const b) ∨
           ∃ k, Caller.flag scope token = some (.value k) ∧ facts.lookup k = some b) := by
  obtain ⟨name,group,u,spec,ts,pick,target,contract,⟨_,_,aligned⟩,_⟩ := selectedArguments parsed
  unfold enter at started
  obtain ⟨facts,seen,started⟩ := Option.bind_eq_some_iff.mp started
  obtain ⟨vs,valuesAt,started⟩ := Option.bind_eq_some_iff.mp started
  cases started
  refine ⟨name,group,u,spec,facts,vs,ts,pick,contract,seen,by rw [target],?_⟩
  intro i arg site isFlag
  obtain ⟨f,term,formal,pos,slot⟩ := aligned i arg site
  obtain ⟨token,rfl,ty,_,via⟩ := parsedFlag slot isFlag
  obtain ⟨len,each⟩ := Origins.position valuesAt
  have bound : i < vs.length := len ▸ (List.getElem?_eq_some_iff.mp site).choose
  have sent := each i
  rw [site,List.getElem?_eq_getElem bound] at sent
  change argumentAt s.cursor s.views facts arg = some vs[i] at sent
  rcases via with ⟨b,eq,rfl⟩ | ⟨k,eq,rfl⟩
  · exact ⟨f,token,b,formal,pos,ty,(List.getElem?_eq_getElem bound).trans sent.symm,.inl eq⟩
  · obtain ⟨b,lookup,value⟩ := Option.map_eq_some_iff.mp sent
    exact ⟨f,token,b,formal,pos,ty,by rw [List.getElem?_eq_getElem bound,← value],.inr ⟨k,eq,lookup⟩⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
