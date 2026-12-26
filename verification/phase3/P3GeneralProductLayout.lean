import P3GeneralTraceDuties

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

-- The declaration order determines placement, even when a constructor,
-- caller or contract lists the fields in a different order.
structure Column where
  path : List Standard.Calls.Field
  offset : Nat
  type : Core.Abi
  deriving DecidableEq

def Column.child (f : Standard.Calls.Field) (x : Column) :=
  {x with path := f::x.path, offset := f.offset + x.offset}

def Column.slice (x : Column) := Core.Records.physical x.type == .base .slice

def columns (c : Standard.Calls.Catalogue) : Nat → Core.Abi → Option (List Column)
  | _,.base .int => some [⟨[],0,.base .int⟩]
  | _,.base .bool => some [⟨[],0,.base .bool⟩]
  | _,.base .slice => some [⟨[],0,.base .slice⟩]
  | _,.protectedSlice => some [⟨[],0,.protectedSlice⟩]
  | 0,_ => none
  | n+1,ty => do
    let (shape,locks) ← Core.Records.split ty
    let members ← Core.Records.fields c shape
    guard (!members.isEmpty && (members.map (·.key)).Nodup)
    let groups ← members.mapM fun f => do
      return (← columns c n (Core.Records.readPart locks f)).map (Column.child f)
    return groups.flatten

def layout (c : Standard.Calls.Catalogue) (ty : Core.Abi) : Option (List Column) := do
  let xs ← columns c (c.records.length+1) ty
  guard (!xs.isEmpty && (xs.map (·.offset)).Nodup &&
    (xs.map fun x => x.path.map (·.key)).Nodup)
  return xs

structure Root where
  name : String
  binder : Site
  type : Core.Abi
  deriving DecidableEq

structure Leaf where
  position : Nat
  root : Root
  column : Column
  deriving DecidableEq

def Leaf.label (x : Leaf) : Component :=
  ⟨String.intercalate "." ((if x.root.name.isEmpty then [] else [x.root.name]) ++
    x.column.path.map (·.key)),x.root.binder,.flat⟩

-- A component is identified by its enclosing declaration and the
-- route inside that declaration, never by its byte offset alone.
-- Reserve a disjoint metadata key for projected slots. The original
-- binding and its specialization are still present in the slot.
def subslot (atRoot : Slot) (x : Column) : Slot :=
  if x.path.isEmpty then atRoot else
    {atRoot with declared := (atRoot.declared.1,("#field." ++
      String.intercalate "." (x.path.map (·.key)),⟨"field",[],[]⟩)::atRoot.declared.2)}

def Leaf.home (x : Leaf) (target : Callee) (serial : Nat) :=
  subslot (slot (x.root.binder,target.2) false serial) x.column

def entries (c : Standard.Calls.Catalogue) (rs : List Root) : Option (List Leaf) := do
  let parts ← rs.zipIdx.mapM fun (r,i) => do
    return (← layout c r.type).map fun x => Leaf.mk i r x
  let flat := parts.flatten
  guard ((flat.map fun x => (x.root.binder,x.column.offset)).Nodup)
  return flat

def components (xs : List Leaf) :=
  (xs.filter (·.column.slice)).map Leaf.label

structure Ports where
  callee : Callee
  catalogue : Standard.Calls.Catalogue
  arguments : List Root
  results : List Root
  inputs : List Leaf
  outputs : List Leaf
  summary : Summary

def derive (h : Surface.Header) : Option Ports := do
  let decl := h.head
  let attributeForm ← h.contract
  let inputs := decl.inputs.map fun f => Root.mk f.name f.binder f.param.type
  let outputs := decl.outputs.map fun r =>
    let (name,key) := r.binder.getD ("",decl.key.1)
    Root.mk name key r.type
  let ins ← entries h.catalogue inputs
  let outs ← entries h.catalogue outputs
  guard (!decl.pureFn && decl.inputs.all (·.param.supplied.isNone))
  let flag := match outputs with
    | [r] => if r.type == .base .bool && !r.name.isEmpty then some r.name else none
    | _ => none
  let spec ← Contracts.resolve ⟨components ins,components outs,flag⟩ attributeForm.terms
  return ⟨decl.key,h.catalogue,inputs,outputs,ins,outs,spec⟩

def selected (host : Platform) (input : Production.Origins.Prepared) (name : String) : Option Ports := do
  let hs ← Surface.callingConvention host.host (← Surface.table host input)
  derive (← hs.lookup name)

end Production.Standard.General.History.SourcePlace.Calls.Products
