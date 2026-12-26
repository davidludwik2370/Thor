import P3FinalValues
import P3GeneralTraceOrigin

/- Observe each call through the source machine. Project a converted
   operand once per named component, before inspecting contract terms.
   An ill-typed projection never manufactures an owner or success bit. -/
namespace Production.Standard.Final.Activation
open PartC (Site Callee Value Shared)
open General General.Spec General.Spec.Calculus General.Source.Sequence.Fold
open Incoming Lifetime
set_option autoImplicit false

-- Native decoding concerns just one already converted value. It must
-- use the same interpretation as argument admission, including alias
-- paths and ticket epochs. Contract.beforeCall checks admissibility.
abbrev Decode := Shared → Ground → Value → Parts

def relative (single : Bool) (p : Ports.Port) (c : Contracts.Component) : Option Ports.Leaf := do
  guard (p.binder == c.binder)
  let path := if c.name == p.name || (single && c.name.isEmpty) then ""
    else (c.name.drop (p.name.length+1)).toString
  let leaf := (path,c.shape)
  guard (Ports.component single p leaf == c)
  return leaf

def operand (ports : List Ports.Port) (single : Bool) (vs : List Value)
    (c : Contracts.Component) : Option (Ground × Value × Ports.Leaf) := do
  guard (ports.length == vs.length)
  let [(p,v)] := (ports.zip vs).filter fun z => (relative single z.1 c).isSome | none
  return (p.type,v,← relative single p c)

def argument (read : Decode) (ps : List Ports.Port) (vs : List Value) (a b : Shared)
    (c : Contracts.Component) : Option Agreement.Argument := do
  let (ty,v,k) ← operand ps false vs c
  let (x,rows,contents) ← (read a ty v).inventory k
  let after := ((read b ty v).inventory k).map (·.2.2)
  return ⟨c,x,rows,contents,after.getD []⟩

def result (read : Decode) (ps : List Ports.Port) (vs : List Value) (a : Shared)
    (c : Contracts.Component) : Option (Contracts.Component × AccessPath) := do
  let (ty,v,k) ← operand ps (ps.length == 1) vs c
  let item ← (read a ty v).inventory k
  return (c,item.1)

def flag (truth : List Value → Bool) (h : Linking.Head Ground) (vs : List Value) :
    Option (Callee × String × Nat × Bool) := do
  let name ← Ports.flag h
  let [⟨_,some (_,site)⟩] := h.outputs | none
  let [v] := vs | none
  return ((site,h.key.2),name,0,truth [v])

def data (read : Decode) (c : Effects.Model) : Contract.Data c where
  paths := History.SourcePlace.Calls.paths c.project
  inputs k vs a b :=
    match c.program.head k,c.clauses k with
    | some h,some (api,_) =>
      api.inputs.filterMap (argument read (h.inputs.map Ports.input) vs a.shared b.shared)
    | _,_ => []
  outputs k vs a :=
    match c.program.head k,c.clauses k with
    | some h,some (api,_) =>
      api.outputs.filterMap (result read (h.outputs.map (Ports.output k.1)) vs a.shared)
    | _,_ => []
  flag k vs := (c.program.head k).bind fun h => flag c.truth h vs

end Production.Standard.Final.Activation
