import P3GeneralMixedParents
import P3GeneralMixedGuardArguments

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

theorem viewDestination {spec args results p key printSite k xs}
    (dest : destination spec args results p key printSite = some (some (.view k xs))) :
    key = some k ∧ printSite = none ∧
      attachment args spec.returns k = some (.view k xs) := by
  unfold destination at dest
  simp only at dest
  split at dest <;> try contradiction
  · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp dest
    cases ret
  · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp dest
    cases ret
  · split at dest
    · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp dest
      cases ret
    obtain ⟨_,_,dest⟩ := Option.bind_eq_some_iff.mp dest
    obtain ⟨v,hit,ret⟩ := Option.bind_eq_some_iff.mp dest
    cases ret
    have was := hit
    unfold attachment at hit
    split at hit <;> try contradiction
    split at hit
    · cases hit
    · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
      cases hit
      exact ⟨rfl,rfl,was⟩

-- A successful publication supplies the *written* actual that
-- justifies it. Boolean positions are still counted, even though
-- they contribute no storage to contract matching.
theorem parentAtSource {lib scope terms output key call k xs v out charges}
    {s : Suspended} (parsed : invokeAt lib scope terms output key = some call)
    (bound : call.bound = some (.view k xs)) (dest : s.pending = call.bound)
    (ok : publish s [v] = some (out,charges)) :
    ∃ name group u spec r cs, ∃ i : Nat, ∃ token, ∃ f : Linking.Formal Ground, ∃ arg : Actual, ∃ a y, terms = [name,group] ∧
      lib.declarations.lookup name.text = some u ∧ u.summary = some spec ∧
      spec.returns = [r] ∧ r.origin = .view cs ∧ key = some k ∧ output = none ∧
      (Standard.Calls.arguments group.body)[i]? = some [token] ∧
      u.sig.head.inputs[i]? = some f ∧ call.args[i]? = some (Operand.slice arg) ∧
      scope.find token .slice = some arg.use.key ∧
      spec.demands.filter (fun d => d.input.binder == f.binder) = [arg.contract] ∧
      arg.contract.input ∈ cs ∧ arg.linear = false ∧
      referent s.cursor s.views arg.use.key [] = some a ∧ location v = some y ∧
      y.descends a.localSlot ∧ a.epoch = y.epoch ∧ y.allocation.owner = none ∧
      (∃ start n wr, a.allocation.project start n wr = some y.allocation) ∧
      charges = [] ∧ out.views = (k,.result y)::s.views := by
  obtain ⟨name,group,u,spec,ts,pick,_,contract,⟨_,_,aligned⟩,attachmentAt⟩ :=
    selectedArguments parsed
  rw [bound] at attachmentAt
  obtain ⟨keyOK,outOK,promise⟩ := viewDestination attachmentAt
  obtain ⟨z,inside,a,y,ref,loc,under,epoch,region,held,_,debts,_,_,saved,_⟩ :=
    projectedFrom (dest.trans bound) ok
  obtain ⟨r,cs,ret,origin,arg,storage,member,same,borrowedAt⟩ := coversSources promise inside
  obtain ⟨item,atCall,actual⟩ := List.mem_filterMap.mp storage
  cases item with
  | literal | bound => cases actual
  | slice x =>
    cases actual
    obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp atCall
    obtain ⟨f,term,formal,input,slot⟩ := aligned i _ pos
    obtain ⟨token,rfl,identified,_,demand,_⟩ := parsedSlice slot
    rw [← same] at ref
    exact ⟨name,group,u,spec,r,cs,i,token,f,_,a,y,ts,pick,contract,ret,origin,keyOK,outOK,
      input,formal,pos,identified,demand,member,borrowedAt,ref,loc,under,epoch,held,region,debts,saved⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
