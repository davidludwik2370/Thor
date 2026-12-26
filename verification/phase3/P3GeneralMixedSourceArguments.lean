import P3GeneralMixedResumption

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- The syntax and the contract use distinct orders. Indexing the
-- clause list by argument position would give the wrong permission
-- when a programmer reorders the attributes.
def Aligned (s : Caller.Scope) (u : Replay.UnitDef) (spec : Contracts.Summary)
    (group : Standard.Calls.Node) (a : Invocation) :=
  let xs := Standard.Calls.arguments group.body
  xs.length = a.args.length ∧ u.sig.head.inputs.length = xs.length ∧
  ∀ i : Nat, ∀ x, a.args[i]? = some x →
    ∃ f ts, u.sig.head.inputs[i]? = some f ∧ xs[i]? = some ts ∧
      parseOperand s spec f ts = some x

theorem selectedArguments {lib s terms output key call}
    (parsed : invokeAt lib s terms output key = some call) :
    ∃ name group u spec, terms = [name,group] ∧
      lib.declarations.lookup name.text = some u ∧ u.sig.head.key = call.target ∧
      u.summary = some spec ∧ Aligned s u spec group call ∧
      destination spec (call.args.filterMap Operand.storage) u.sig.head.outputs call.site key output =
        some call.bound := by
  unfold invokeAt at parsed
  split at parsed <;> try contradiction
  rename_i name group
  obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨u,decl,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨spec,contract,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨_,length,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨inputs,actual,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨site,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨_,dest,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  cases parsed
  refine ⟨name,group,u,spec,rfl,decl,rfl,contract,?_,dest⟩
  have len : (Standard.Calls.arguments group.body).length = u.sig.head.inputs.length := by
    simp [guard,failure] at length
    exact length.1
  obtain ⟨count,each⟩ := Origins.position actual
  rw [List.length_zip,← len,Nat.min_self] at count
  refine ⟨count,len.symm,?_⟩
  intro i x position
  have pair := each i
  rw [position] at pair
  obtain ⟨⟨f,ts⟩,both,selected⟩ := Option.bind_eq_some_iff.mp pair
  rw [List.getElem?_zip_eq_some] at both
  exact ⟨f,ts,both.1,both.2,selected⟩

theorem parsedSlice {s spec f ts x}
    (got : parseOperand s spec f ts = some (.slice x)) :
    ∃ token, ts = [token] ∧ s.find token .slice = some x.use.key ∧ token.site = x.use.site ∧
      spec.demands.filter (fun d => d.input.binder == f.binder) = [x.contract] ∧
      Replay.tag f.param.type = some 2 ∧ x.contract.destination = none := by
  unfold parseOperand at got
  split at got <;> try contradiction
  rename_i token
  dsimp only at got
  split at got
  · obtain ⟨_,_,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨flag,_,got⟩ := Option.bind_eq_some_iff.mp got
    cases flag <;> cases got
  · rename_i tag
    split at got <;> try contradiction
    rename_i d chosen
    obtain ⟨_,mode,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨key,found,got⟩ := Option.bind_eq_some_iff.mp got
    cases got
    simp [guard,failure] at mode
    exact ⟨token,rfl,found,rfl,chosen,tag,mode.1⟩
  · contradiction

-- A dynamic argument at any position is the value offered from the
-- declaration found for that token, under the right formal's demand.
theorem argumentFromSource {lib scope terms output key call} {s : Suspended}
    {serial st} (parsed : invokeAt lib scope terms output key = some call)
    (started : enter s serial call = some st) :
    ∃ name group u spec vs, terms = [name,group] ∧ lib.declarations.lookup name.text = some u ∧
      u.summary = some spec ∧ st.current = .call u.sig.head.key call.site vs ∧
      st.serial = serial ∧ vs.length = (Standard.Calls.arguments group.body).length ∧
      ∀ i : Nat, ∀ arg, call.args[i]? = some (.slice arg) → ∃ value, vs[i]? = some value ∧
        ∃ token f a b, (Standard.Calls.arguments group.body)[i]? = some [token] ∧
          scope.find token .slice = some arg.use.key ∧ u.sig.head.inputs[i]? = some f ∧
          spec.demands.filter (fun clause => clause.input.binder == f.binder) = [arg.contract] ∧
          referent s.cursor s.views arg.use.key [] = some a ∧ location value = some b ∧
          b.epoch = a.epoch ∧ b.lineage = a.lineage ∧ (∀ h, b.current h ↔ a.current h) ∧
          (if arg.linear
           then b = a ∧ a.epoch.isSome ∧ a.allocation.owner = a.epoch
           else b.allocation = Core.Fixed.borrow a.allocation ∧ b.allocation.owner = none) := by
  obtain ⟨name,group,u,spec,line,decl,target,contract,⟨size,_,aligned⟩,_⟩ :=
    selectedArguments parsed
  obtain ⟨vs,atCall,serialOK,len,args⟩ := delivered started
  rw [← target] at atCall
  refine ⟨name,group,u,spec,vs,line,decl,contract,atCall,serialOK,(size.trans len).symm,?_⟩
  intro i arg actual
  obtain ⟨f,ts,formal,term,found⟩ := aligned i _ actual
  obtain ⟨token,rfl,keyAt,_,demand,_⟩ := parsedSlice found
  obtain ⟨v,a,b,hit,lookup,whereAt,_,via,epoch,current,typed⟩ := args i _ actual
  exact ⟨v,hit,token,f,a,b,term,keyAt,formal,demand,lookup,whereAt,epoch,via,current,typed⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
