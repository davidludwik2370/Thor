import P3GeneralBindOrigin
import P3GeneralCallScope
import P3GeneralOriginActions

namespace Production.Standard.General.History.SourcePlace.Calls
open PartC Control Lifetime Linking Agreement Agreement.Activation
set_option autoImplicit false

-- The result site is retained even for an unnamed return. Named
-- results use the binder in the specialized signature instead.
structure Profile where
  head : Head Ground
  resultAt : Site

def component (f : Formal Ground) : Contracts.Component := ⟨f.name,f.binder,.flat⟩

def argument (x : Local) : Option Argument :=
  (location (formal x)).map fun path => ⟨component x.formal,path,[],[],[]⟩

def incoming (d : Profile) (n : Nat) (args : List Datum) : Option (List Argument) :=
  (d.head.enter args n).map fun locals => locals.filterMap argument

def label (d : Profile) (r : Result Ground) : Contracts.Component :=
  let (name,binder) := r.binder.getD ("",d.resultAt)
  ⟨name,binder,.flat⟩

def outgoing (d : Profile) (results : List Datum) :=
  (d.head.outputs.zip results).filterMap fun (r,v) =>
    (location v).map fun path => (label d r,path)

-- Only the actual named boolean at the exit can guard a transfer.
-- Revision zero is the single publication to the caller, independent
-- of how often a named result was assigned inside the procedure.
def outcome (d : Profile) (results : List Datum) :
    Option (Callee × String × Nat × Bool) :=
  match d.head.outputs,results with
  | [⟨.native "bool",some (name,binder)⟩],[.flag b] =>
    some ((binder,d.head.key.2),name,0,b)
  | _,_ => none

-- Require the packs before projecting anything. In particular zip
-- truncation or the fallback in Data.inputs cannot validate a call.
def Fits (d : Profile) (args results : List Datum) :=
  args.map typeOf = d.head.signature.arguments.map Parameter.type ∧
  results.map typeOf = d.head.signature.results ∧
  (d.head.inputs.map Formal.binder).Nodup ∧
  ((d.head.outputs.map (label d)).map Contracts.Component.binder).Nodup

def data (p : Project Datum) (d : Profile) (n : Nat) : Stack.Data p where
  paths := paths p
  inputs _ args _ _ := (incoming d n args).getD []
  outputs _ vs _ := outgoing d vs
  flag _ vs := outcome d vs

theorem framed {d : Profile} {args results} (ok : Fits d args results) (n : Nat) :
    ∃ locals, d.head.enter args n = some locals ∧
      incoming d n args = some (locals.filterMap argument) ∧
      (d.head.outputs.zip results).map Prod.snd = results := by
  have len : d.head.inputs.length = args.length := by
    simpa [Head.signature] using congrArg List.length ok.1.symm
  have size : results.length = d.head.outputs.length := by
    simpa [Head.signature] using congrArg List.length ok.2.1
  unfold incoming
  simp only [Head.enter,len,↓reduceIte,Option.map_some]
  exact ⟨_,rfl,rfl,List.map_snd_zip (Nat.le_of_eq size)⟩

theorem exactInput {d : Profile} {n actual args} (hit : incoming d n actual = some args)
    {a : Argument} (mem : a ∈ args) :
    ∃ row ∈ d.head.inputs, a.component = component row ∧
      a.path.localSlot = slot (row.binder,d.head.key.2) false n ∧
      ∃ v ∈ actual, ∃ old, location v = some old ∧ a.path.descends old.localSlot ∧
        a.path.allocation.base = old.allocation.base ∧ a.path.epoch = old.epoch ∧
        (a.path.allocation.mutable ↔ row.param.permission ≠ .readOnly ∧ old.allocation.mutable) := by
  obtain ⟨locals,bound,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨x,inside,generated⟩ := List.mem_filterMap.mp mem
  obtain ⟨via,place,rfl⟩ := Option.map_eq_some_iff.mp generated
  obtain ⟨key,old,prior,held⟩ := substituted bound inside place
  obtain ⟨names,values,_⟩ := passed bound
  exact ⟨x.formal,names ▸ List.mem_map_of_mem inside,rfl,key,x.value,
    values ▸ List.mem_map_of_mem inside,old,prior,held⟩

end Production.Standard.General.History.SourcePlace.Calls
