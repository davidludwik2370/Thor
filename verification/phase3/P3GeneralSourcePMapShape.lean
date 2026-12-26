import P3GeneralSourceWorkLanes
import P3GeneralService

namespace Production.Standard.General.Source.Raw.ParallelMap
open PartC (Callee Site Value)
open Sequence.Fold Control Resolved.Core
set_option autoImplicit false

-- The same logical field list determines both accepted output types
-- and their positional writes. An omitted result type retains names.
def allowed (fields : Ground → Option Types.Members) (rs : List (Result Ground))
    (requested : Option Ground) : Bool :=
  match rs,requested with
  | _,none => decide (Application.fields rs |>.map Prod.fst |>.Nodup)
  | [],some _ => false
  | [r],some t => t == r.type
  | _::_::_,some t => (fields t).any fun fs => fs.map Prod.snd == rs.map Result.type

theorem exactShape (fields : Ground → Option Types.Members) (rs : List (Result Ground))
    (requested : Option Ground) :
    allowed fields rs requested ↔ Services.shape fields rs requested := by
  cases requested with
  | none => simp [allowed,Services.shape]
  | some t =>
    match rs with
    | [] | [_] => simp [allowed,Services.shape]
    | _::_::_ => cases e : fields t <;> simp [allowed,Services.shape,e]

-- Native record offsets come from the same layout as direct member
-- projection. The anonymous result also has a concrete, ordered layout.
def columns (lookup : Types.Lookup) (t : Ground) : Option (Calls.Shape × List Calls.Field) := do
  let members ← Types.members lookup t
  let fields ← members.mapM fun (name,u) => do return (name,← Types.representation lookup u)
  let s ← match t with
    | .aggregate "struct" _ => Records.recordLayout "pmap-result" fields
    | _ => do
      let .record s ← Types.representation lookup t | none
      pure s
  guard (s.layout.fields.length == fields.length)
  let fs ← (s.layout.fields.zip fields).mapM fun ((name,pos,k),(label,ty)) => do
    guard (name == label && ty.name == k && pos+ty.width ≤ s.layout.width)
    return (⟨label,pos,ty⟩ : Calls.Field)
  return (s,fs)

structure Storage where
  type : Ground
  layout : Calls.Ty
  split : Option (List Calls.Field)

def storage (lookup : Types.Lookup) (t : Ground) (split : Bool) : Option Storage := do
  if split then
    let (s,fs) ← columns lookup t
    return ⟨t,.record s,some fs⟩
  return ⟨t,← Types.representation lookup t,none⟩

structure Shape where
  job : Storage
  arity : Nat
  result : Option Storage

def shape (lookup : Types.Lookup) (job : Ground) (fn : Linking.Head Ground)
    (specified : Option Ground) : Option Shape := do
  guard (fn.convention == "odin" && fn.inputs.all fun x =>
    !x.param.variadic && x.param.supplied.isNone)
  let arity := fn.inputs.length
  let fields := Types.members lookup
  let actual ← Services.unpack arity false job ((fields job).map (·.map Prod.snd))
  guard (actual == fn.inputs.map (·.param.type))
  guard (allowed fields fn.outputs specified)
  let input ← storage lookup job (arity != 1)
  let output ← (Services.packed fn.outputs specified).mapM fun t =>
    storage lookup t (fn.outputs.length > 1)
  return ⟨input,arity,output⟩

def unpack (s : Shape) (v : Value) : Option (List Item) := do
  let one := Item.data (← Records.decode s.job.layout v)
  let fields ← s.job.split.mapM fun fs => fs.mapM fun f => do return Item.data (← Records.project v f)
  Services.unpack s.arity false one fields

def pack (out : Storage) (xs : List Item) : Option Value := do
  let ds ← xs.mapM fun x => do
    let .data d := x | none
    return d
  let row ← match out.layout,out.split with
    | .record shape,some fs => Records.build shape fs ds
    | _,none => do
      let [v] := ds | none
      pure v
    | _,_ => none
  let v ← Rights.encode row
  guard (v.ty == out.layout.native && v.bits.length == out.layout.width)
  return v

end Production.Standard.General.Source.Raw.ParallelMap
