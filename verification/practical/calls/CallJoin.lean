import CallDispatch
import CallContracts

namespace Practical.Calls.Join
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Linking Activation
set_option autoImplicit false

-- Select the use by position in the actual caller. A separate attempt
-- is checked at the argument heap on each visit, including a recursive
-- visit with a different activation serial or different handles.
variable {cat : Graph.Catalog Activation.Code} {root fromKey k : Callee}
    {u : Graph.Use} {x : Activation.Input} {cont : Resume.Caller} {ban : Bool}

structure Site (cat : Graph.Catalog Activation.Code) (fromKey : Callee) (u : Graph.Use) : Prop where
  present : ∃ node, Graph.find cat fromKey = some node ∧ u ∈ node.calls
  active : u.active

theorem enters (member : Site cat fromKey u)
    (typed : Graph.slots cat) (check : Dispatch.check cat u x cont ban)
    (actual : Targets.Eval u.env u.expr (some k)) (serial : Nat) :
    ∃ node locals, Graph.find cat k = some node ∧ node.key = k ∧
    Functions.supports (Graph.model cat (body x)) (Graph.edge cat fromKey u k) ∧
    (Graph.head cat node).enter x.args serial = some locals ∧
    locals.map Linking.Input.value = x.args ∧
    (∀ l ∈ locals, l.storage = slot (l.formal.binder,k.2) false serial) ∧
    (∀ v i, (v,i) ∈ x.args.zipIdx →
      Functions.validArgument (body x node.code) (start x node.code) node.code.inspected v.window) ∧
    Functions.PureBody (body x node.code) ∧ Resume.verify x node.code cont ban := by
  obtain ⟨caller,here,inside⟩ := member.present
  obtain ⟨node,hit,key,family,size,_,verified⟩ := Dispatch.selected check member.active actual
  have checked := (Bool.and_eq_true_iff.mp verified).1
  have enter : ∃ ls, (Graph.head cat node).enter x.args serial = some ls := by
    simp [Head.enter,size]
  obtain ⟨ls,called⟩ := enter
  refine ⟨node,ls,hit,key,?_,called,(passed called).2.1,?_,
    fun _ _ pos => (valid checked pos).1,pureBody checked,verified⟩
  · refine ⟨Graph.head cat caller,Graph.head cat node,?_,?_,(Graph.unique here).2.1,key,
      typed caller (Graph.unique here).1 u inside,?_⟩
    · simp [Graph.model,Graph.edge,here]
    · simp [Graph.model,Graph.edge,hit]
    · change ParameterUse.Fits cat.facts (cat.types u.family).signature (Graph.head cat node)
      rw [← family]
      exact ParameterUse.direct _ (Graph.head cat node)
  · intro l mem
    simpa only [Graph.head,key] using (passed called).2.2 _ mem

theorem reaches (member : Site cat fromKey u)
    (prior : Functions.Reaches (Graph.model cat (body x)) root fromKey)
    (actual : Targets.Eval u.env u.expr (some k)) :
    Functions.Reaches (Graph.model cat (body x)) root k := by
  obtain ⟨node,here,inside⟩ := member.present
  exact .via (e := Graph.edge cat fromKey u k) prior
    ⟨_,_,_,_,here,inside,member.active,actual,rfl⟩

-- No declaration-only reasoning at an erased call. Bind each callee to
-- its own evidence. The concrete frame belongs to that same key.
theorem agreement (member : Site cat fromKey u)
    (typed : Graph.slots cat) (check : Dispatch.check cat u x cont ban)
    {lookup call serial records}
    (summary : Contracts.review u ⟨lookup,call,serial,x.heap⟩ records)
    (actual : Targets.Eval u.env u.expr (some k)) :
    Functions.supports (Graph.model cat (body x)) (Graph.edge cat fromKey u k) ∧
    ∃ s event, lookup k = some s ∧ records k = some event ∧ event.target = k ∧
      event.location.call = call ∧ event.location.serial = serial ∧ event.observed.before = x.heap ∧
      Agreement.Holds s event.observed ∧ Agreement.accounts s event.observed [] := by
  obtain ⟨_,_,_,_,supports,_⟩ := enters member typed check actual serial
  obtain ⟨s,event,selected,found,target,site,index,heap,approved⟩ :=
    Contracts.actual summary member.active actual
  exact ⟨supports,s,event,selected,found,target,site,index,heap,Contracts.holds approved⟩

end Practical.Calls.Join
