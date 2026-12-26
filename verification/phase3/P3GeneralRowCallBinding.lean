import P3GeneralRowCallSites

namespace Production.Standard.General.History.Origins.Storage.Source
open PartC (Site)
open Contracts.Rows Contracts.Rows.Caller Resolved.Core.Transfer.Lists.Descriptor
set_option autoImplicit false

-- Select by the resolved formal, then read that formal's actual.
-- Only the two exclusive operands of this profile have representations.
def operand (p : Procedure) (a : Call) (src dst : Site) (w : Window)
    (name : String) : Option (Resolved.Core.Transfer.Lists.Descriptor.Operand Unit) := do
  let formal ← Contracts.lookup p.env.storage name
  let use ← a.inputs.lookup formal.binder
  match formal.shape with
  | .flat =>
    guard (use.key = src)
    return .payload w
  | .list =>
    guard (use.key = dst)
    let ptr ← address (localAt use.key) [] (fun _ => none)
    return .other (.inl ptr)
  | _ => none

def arguments (p : Procedure) (a : Call) (src dst : Site) (w : Window) :=
  p.parameters.mapM (operand p a src dst w)

structure Instance where
  proc : Procedure
  demand : Contracts.Demand
  receiver : Contracts.Component
  branch : Contracts.Rows.Path
  actuals : List (Resolved.Core.Transfer.Lists.Descriptor.Operand Unit)

def bind (a : Call) (site src dst : Site) (w : Window) (p : Procedure) : Option Instance := do
  let [d] := p.obligations | none
  let dest ← d.destination
  let fromArg ← a.inputs.lookup d.input.binder
  let toArg ← a.inputs.lookup dest.binder
  guard (src ≠ dst ∧ fromArg.key = src ∧ toArg.key = dst ∧ a.inputs.length = 2 ∧ a.flags.isEmpty = true)
  let args ← arguments p a src dst w
  -- Caller activation zero, callee identified by this unique call site.
  let pair ← prepare p d [] (a.atCall.2.1+1) args
  guard (pair = ⟨w,(localAt dst,[])⟩)
  let paths ← exits p
  guard (a.paths = paths)
  let [x] := paths.filter (fun b =>
    b.log == [⟨site,d.input.binder,.append dest.binder true⟩] && b.value == some true) | none
  return ⟨p,d,dest,x,args⟩

theorem bound {a site src dst w p instance'}
    (ok : bind a site src dst w p = some instance') :
    instance'.proc = p ∧ instance'.demand ∈ p.obligations ∧
    instance'.demand.destination = some instance'.receiver ∧
    arguments p a src dst w = some instance'.actuals ∧
    prepare p instance'.demand [] (a.atCall.2.1+1) instance'.actuals =
      some ⟨w,(localAt dst,[])⟩ ∧
    exits p = some a.paths ∧ instance'.branch ∈ a.paths ∧
    instance'.branch.log =
      [⟨site,instance'.demand.input.binder,.append instance'.receiver.binder true⟩] ∧
    instance'.branch.value = some true := by
  unfold bind at ok
  split at ok <;> try contradiction
  rename_i d demands
  obtain ⟨dest,target,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨args,values,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pair,call,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,same,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,again,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i x filtered
  cases ok
  simp [guard,failure] at same again
  subst pair xs
  have accepted : x ∈ a.paths ∧
      (x.log == [⟨site,d.input.binder,.append dest.binder true⟩] && x.value == some true) = true :=
    List.mem_filter.mp (filtered.symm ▸ List.mem_singleton_self _)
  simp at accepted
  exact ⟨rfl,by simp [demands],target,values,call,ran,accepted⟩

end Production.Standard.General.History.Origins.Storage.Source
