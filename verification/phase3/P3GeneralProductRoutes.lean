import P3GeneralProductPositions
import P3GeneralProductSource

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

open Agreement.Activation

-- A slice crossing an input boundary keeps its backing address, even
-- when this activation has only read access to an owner's storage.
theorem supplied {d n args localValues} {i : Nat} {x v a}
    (ok : enter d n args = some localValues)
    (decl : d.inputs[i]? = some x) (slice : x.column.slice)
    (item : localValues[i]? = some v) (ref : location v = some a) :
    ∃ original b, args[i]? = some original ∧ location original = some b ∧
      a.localSlot = x.home d.callee n ∧ a.epoch = b.epoch ∧
      a.allocation.base = b.allocation.base ∧ a.allocation.size = b.allocation.size ∧
      a.lineage = b.localSlot :: b.lineage := by
  obtain ⟨_,_,each⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨y,source⟩,atPair,read⟩ := Option.bind_eq_some_iff.mp
    (((Origins.position each).2 i).trans item)
  obtain ⟨left,right⟩ := List.getElem?_zip_eq_some.mp atPair
  change d.inputs[i]? = some y at left
  rw [decl] at left
  cases left
  simp only [slice,Bool.not_true,Bool.false_eq_true,ite_false] at read
  split at read <;> try contradiction
  split at read <;> try contradiction
  split at read
  · obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp read
    cases out
    cases ref
    exact ⟨_,_,right,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp next
    cases out
    cases ref
    exact ⟨_,_,right,rfl,rfl,rfl,rfl,rfl,rfl⟩


def InputAt (d : Ports) (n : Nat) (args : List Datum) (c : Component) (a : AccessPath) :=
  ∃ i : Nat, ∃ x v b, d.inputs[i]? = some x ∧ x.column.slice ∧ x.label = c ∧
    args[i]? = some v ∧ location v = some b ∧
    a.localSlot = x.home d.callee n ∧ a.epoch = b.epoch ∧
    a.allocation.base = b.allocation.base ∧ a.allocation.size = b.allocation.size ∧
    a.lineage = b.localSlot :: b.lineage

theorem inPack {d n args locals c a} (ready : frameAt d n args = some locals)
    (given : (c,a) ∈ locals.1) : InputAt d n args c a := by
  obtain ⟨values,prepared,next⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨locations,whereAt,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
  cases next
  obtain ⟨i,x,v,decl,item,slice,label,loc⟩ := (exactPlace whereAt).mp given
  obtain ⟨source,b,fromHere⟩ := supplied prepared decl slice item loc
  exact ⟨i,x,source,b,decl,slice,label,fromHere⟩

-- Identify the actual operand and the returned value at the two ends
-- of the *same* call. There is no externally supplied alias map.
theorem crossing {p rows z} (run : Recovered p rows z) :
    ∃ q t k xs ys vs,
      Agreement.Activation.Run (scope p z.unit.ports z.site) z.site.id q t k xs ys ∧
      Stack.exiting (α := Datum) z.site.outer t.2 = some vs ∧
      (∀ a ∈ z.frame.inputs, InputAt z.unit.ports z.site.id.serial
        (Stack.args (α := Datum) q.2.current) a.component a.path) ∧
      (∀ c a, (c,a) ∈ z.frame.outputs ↔
        ∃ i : Nat, ∃ x v, z.unit.ports.outputs[i]? = some x ∧ vs[i]? = some v ∧
          x.column.slice ∧ x.label = c ∧ location v = some a) := by
  obtain ⟨_,q,t,k,xs,ys,vs,locals,outs,ran,exited,entry,output,obs,_⟩ := run
  refine ⟨q,t,k,xs,ys,vs,ran,exited,?_,?_⟩
  · rw [obs]
    simp only [observe,scope,Stack.scope,projection,entry,Option.map_some,Option.getD_some]
    intro a member
    obtain ⟨⟨c,b⟩,given,rfl⟩ := List.mem_map.mp member
    exact inPack entry given
  · rw [obs]
    simp only [observe,scope,Stack.scope,projection,exited,output,Option.getD_some]
    exact fun _ _ => exactPlace output

end Production.Standard.General.History.SourcePlace.Calls.Products
