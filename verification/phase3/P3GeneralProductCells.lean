import P3GeneralProductProgram

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

-- Inline cells are local to one activation. The address is the root
-- declaration instance and the path to the subobject. A saved address
-- remains the same if an assignment replaces the enclosing value.
structure Address where
  root : Slot
  path : List Standard.Calls.Field
  type : Core.Abi

abbrev Catalogue := Standard.Calls.Catalogue
abbrev Payload := List (Option Datum)
abbrev Cells := List (Slot × Option Datum)

-- A missing key means that the slot is absent. A present key with
-- no referent denotes the zero slice, with no synthetic allocation.
def zero : Core.Abi → Option (Option Datum)
  | .base .int => some (some (.int 0))
  | .base .bool => some (some (.flag false))
  | .base .slice | .protectedSlice => some none
  | _ => none

def Address.keys (a : Address) (c : Catalogue) : Option (List (Slot × Column)) := do
  let xs ← layout c a.type
  let locs := xs.map fun x => (subslot a.root {x with path := a.path ++ x.path},x)
  guard (locs.map Prod.fst).Nodup
  return locs

def Address.child (a : Address) (c : Catalogue) (f : Standard.Calls.Field) : Option Address := do
  let (shape,locks) ← Core.Records.split a.type
  guard ((← Core.Records.fields c shape).contains f)
  return ⟨a.root,a.path ++ [f],Core.Records.readPart locks f⟩

def Address.initial (a : Address) (c : Catalogue) : Option Cells := do
  (← a.keys c).mapM fun (k,x) => do return (k,← zero x.type)

def Address.read (a : Address) (c : Catalogue) (s : Cells) : Option Payload := do
  (← a.keys c).mapM fun (k,_) => s.lookup k

def Address.prepare (a : Address) (c : Catalogue) (vs : Payload) : Option Cells := do
  let keys ← a.keys c
  guard (keys.length == vs.length)
  (keys.zip vs).mapM fun ((k,x),v) => do
    match v with
    | none => guard x.slice; return (k,none)
    | some y =>
      guard (holds x.type y)
      return (k,some (rebind k (x.type == .protectedSlice) y))

def disjoint (xs ys : Cells) := (xs.map Prod.fst).all fun k => (ys.lookup k).isNone

-- Replace precisely the destination leaves, preserving sibling cells.
-- This operation cannot issue a release for an overwritten owner.
def replace (s writes : Cells) : Cells :=
  s.map fun (k,v) => (k,(writes.lookup k).getD v)

def Address.write (a : Address) (c : Catalogue) (vs : Payload) (s : Cells) :
    Option (Cells × List Datum) := do
  let writes ← a.prepare c vs
  guard (writes.all fun (k,_) => (s.lookup k).isSome)
  return (replace s writes,writes.filterMap Prod.snd)

def Address.retire (a : Address) (c : Catalogue) (s : Cells) : Option Cells := do
  guard a.path.isEmpty
  let keys := (← a.keys c).map Prod.fst
  guard (keys.all fun k => (s.lookup k).isSome)
  return s.filter fun (k,_) => !keys.contains k

inductive Operand where
  | value (o : Object)
  | place (a : Address)
  | partialValue (type : Core.Abi) (xs : Payload)

def Operand.payload (ty : Core.Abi) : Operand → Option Payload
  | .value x => if x.fits ty then some (x.values.map some) else none
  | .partialValue t xs => if ty == t then some xs else none
  | .place _ => none

def Operand.material : Operand → Option Object
  | .value x => some x
  | _ => none

def snapshot (c : Catalogue) (t : Core.Abi) (xs : Payload) : Option Operand := do
  if let some vs := xs.mapM id then return .value (← makeObject c t vs)
  let cols ← layout c t
  guard (cols.length == xs.length && (cols.zip xs).all fun (col,v) =>
    match v with | some x => holds col.type x | none => col.slice)
  return .partialValue t xs

-- One field can already be initialized when its siblings are still nil.
def projectField (c : Catalogue) (t : Core.Abi) (xs : Payload) (f : Standard.Calls.Field) :
    Option Operand := do
  let (shape,locks) ← Core.Records.split t
  guard ((← Core.Records.fields c shape).contains f)
  let layoutAt ← layout c t
  guard (layoutAt.length == xs.length)
  let part := (layoutAt.zip xs).filter fun (col,_) => col.path.head? == some f
  snapshot c (Core.Records.readPart locks f) (part.map Prod.snd)

end Production.Standard.General.History.SourcePlace.Calls.Products
