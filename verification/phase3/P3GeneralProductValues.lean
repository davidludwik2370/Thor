import P3GeneralProductLayout

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

-- Record values are immutable copies of the inline data, in layout
-- order. The headers continue to denote the original backing stores.
-- These values are snapshots. Mutable local and result storage,
-- including nested field replacement, lives separately in Cells.
inductive Object where
  | atom (value : Datum)
  | record (shape : Standard.Calls.Shape) (cell : Bool) (items : List Datum)

def Object.values : Object → List Datum
  | .atom v => [v]
  | .record _ _ vs => vs

def Object.single : Object → Option Datum
  | .atom v => some v
  | _ => none

def holds (ty : Core.Abi) (v : Datum) : Bool :=
  match ty,v with
  | .base .int,.int _ | .base .bool,.flag _ => true
  | .base .slice,.slice elem _ _ | .protectedSlice,.slice elem _ _ =>
    Replay.tag elem.source == some 0 && elem.width == wordInt.width
  | _,_ => false

def valid (xs : List Column) (vs : List Datum) :=
  xs.length == vs.length && (xs.zip vs).all fun (x,v) => holds x.type v

def makeObject (c : Standard.Calls.Catalogue) (ty : Core.Abi) (vs : List Datum) :
    Option Object := do
  guard (valid (← layout c ty) vs)
  if let some (shape,_) := Core.Records.split ty then
    return .record shape false vs
  let [v] := vs | none
  return .atom v

def Object.fits (ty : Core.Abi) : Object → Bool
  | .atom v => holds ty v
  | .record shape false _ => Core.Records.physical ty == .base (.record shape)
  | _ => false

-- Do not let equal flattened widths hide a change of product boundary.
def flatten (c : Standard.Calls.Catalogue) (rs : List Root) (xs : List Object) :
    Option (List Datum) := do
  guard (rs.length == xs.length)
  let packets ← (rs.zip xs).mapM fun (r,x) => do
    guard (x.fits r.type && valid (← layout c r.type) x.values)
    pure x.values
  return packets.flatten

def unpack (c : Standard.Calls.Catalogue) : List Root → List Datum → Option (List Object)
  | [],[] => some []
  | [],_::_ => none
  | r::rs,vs => do
    let width := (← layout c r.type).length
    let value ← makeObject c r.type (vs.take width)
    return value :: (← unpack c rs (vs.drop width))

-- Initializers have already run in written order. A field key is
-- consumed once. Reordering here must never reevaluate an operand.
def construct (c : Standard.Calls.Catalogue) (shape : Standard.Calls.Shape)
    (written : List Standard.Calls.Field) (xs : List Object) : Option Object := do
  let members ← Core.Records.fields c shape
  guard (written.length == xs.length && written.length == members.length &&
    (written.map (·.key)).Nodup)
  let parts ← members.mapM fun f => do
    let v ← (written.zip xs).lookup f
    guard (v.fits (Core.Records.fieldAbi f.ty))
    pure v.values
  makeObject c (.base (.record shape)) parts.flatten

def field (c : Standard.Calls.Catalogue) (f : Standard.Calls.Field)
    (obj : Object) : Option Object := do
  let .record shape false vs := obj | none
  guard ((← Core.Records.fields c shape).contains f)
  let xs ← layout c (.base (.record shape))
  guard (valid xs vs)
  let selected := (xs.zip vs).filterMap fun (x,v) =>
    if x.path.head? == some f then some v else none
  makeObject c (Core.Records.fieldAbi f.ty) selected

def bindAtoms (key : Slot) (xs : List Column) (vs : List Datum) : Option (List Datum) := do
  guard (valid xs vs)
  return (xs.zip vs).map fun (x,v) => rebind (subslot key x) (x.type == .protectedSlice) v

def attach (c : Standard.Calls.Catalogue) (key : Slot) : Object → Option Object
  | .atom v => some (.atom (rebind key false v))
  | .record shape cell vs => do
    let xs ← layout c (.base (.record shape))
    return .record shape cell (← bindAtoms key xs vs)

theorem validArity {xs vs} (ok : valid xs vs) :
    xs.length = vs.length ∧ ∀ i : Nat, ∀ x v, xs[i]? = some x → vs[i]? = some v →
      holds x.type v := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  exact ⟨ok.1,fun i x v a b => ok.2 (x,v) (List.mem_of_getElem?
    (List.getElem?_zip_eq_some.mpr ⟨a,b⟩ : (xs.zip vs)[i]? = some (x,v)))⟩

end Production.Standard.General.History.SourcePlace.Calls.Products
