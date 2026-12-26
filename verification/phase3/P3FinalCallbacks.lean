import P3FinalTrials

namespace Production.Standard.Final.Signatures
open PartC (Callee Site Value)
open General General.Spec General.Source General.Spec.Calculus
open Source.Sequence.Fold Scopes Written
open ThorFrontParse (Tree)
set_option autoImplicit false

-- Only references across the enclosing signature boundary participate
-- in lifting. The ordinary lexical judgment handles globals and locals.
def dependencies (u : Frontend.Unit) (prior : List SlotText)
    (own : List Point) (n : Tree) : Option Defaults.Reference := do
  let name := (Raw.header n).name
  if let some z := own.find? (·.name == name) then
    return .independent (Raw.site u z.id)
  if let some arg := prior.find? (·.name == name) then
    if !arg.erased then return .runtime arg.pos
    return .earlier arg.pos ((if arg.typePort then "$" else "") ++ name)
  let b ← (points prior).find? (·.name == name)
  return .earlier (Raw.site u b.id) ((if b.dim then "" else "$") ++ name)

def inlineAt (h : SignatureText) (j : Nat) : Option InlineAt := do
  let u := h.decl.unit
  let x ← h.ins[j]?
  let lit ← Raw.Types.inlineLiteral x.field
  let sig ← Raw.child lit "type"
  let body ← Raw.child lit "body"
  let args ← Raw.child sig "params"
  let params ← columns u (← Raw.Types.formals sig)
  let localNames := params.map SlotText.name ++
    ((Raw.child sig "results").toList.flatMap Raw.children).flatMap fun f =>
      (Raw.Types.fieldNames f).getD []
  let own := points params
  let uses := dependencies u (h.ins.take j) own
  let ins := (Raw.Types.identifiers args).filterMap uses
  let outs := ((Raw.child sig "results").toList.flatMap Raw.Types.identifiers).filterMap uses
  let refs := ((Raw.Types.identifiers body).filter fun n =>
    !localNames.contains (Raw.header n).name).filterMap uses
  let holes := (own.eraseDupsBy (fun p q => p.name == q.name)).map fun p =>
    Defaults.Hole.mk (Raw.site u p.id) ((own.filter (·.name == p.name)).map Point.atSlot)
  return ⟨x.pos,⟨Raw.site u lit,x.ty.isSome,ins,outs,refs⟩,holes⟩

def helpers (h : SignatureText) :=
  (h.ins.zipIdx.filter fun (x,_) => (Raw.Types.inlineLiteral x.field).isSome).mapM
    (fun z => inlineAt h z.2)

def table (s : Raw.Universe) (m : Project) :=
  ∀ d ∈ m.program.source, activeHeader s m d ∧
    ∀ h, competing s m h d.key.1 → h.decl.owners = d.enclosing →
      helpers h = some (m.basis.calls.inlineAt d.key) ∧
      (Raw.Types.inlineFault h.decl.unit h.sig).isNone

def prototype (s : Raw.Universe) (m : Project) (v : Place) (t : Tree) :
    Option Raw.Types.Prototype := do
  let a := m.basis.names.answers
  let lookup := Raw.Types.definitions s a
  let values := Raw.constants s a a
  let part ← Raw.Types.readScoped s a v.unit v.frames lookup values t
  match part with
  | .target h | .procedure h => return h
  | .applied _ (some h) => return h
  | _ => none

def declaredPort (v : Place) (p : Site) : Option Tree := do
  guard (["Field","Declaration"].contains (kind v.node))
  let ns ← Raw.group v.node "names"
  let j ← ns.findIdx? (fun x => Raw.site v.unit x == p)
  if let some t := Raw.child v.node "type" then return t
  let vs ← Raw.group v.node "values"
  guard (vs.length == ns.length)
  vs[j]?

def viaStorage (s : Raw.Universe) (m : Project) (v : Place) (f : Tree)
    (proto : Raw.Types.Prototype) :=
  let n := m.basis.names
  ∃ path binding base t, use (v.down f v.frames) = some path ∧
    NameRules.selects n.project n.answers n.environment v.key path (.original binding) ∧
    n.declarations binding.site = .storage ∧
    atSource s m base ∧ declaredPort base binding.site = some t ∧ prototype s m base t = some proto

def defaultsOf (m : Project) : Raw.Types.Prototype → Option (List (Site × Value))
  | .mk h ds .. => do
    let defaults ← ds.mapM fun (p,x) => do
      let [v] := Resolved.Core.Early.encode [x] | none
      return (p,v)
    return defaults ++ h.inputs.filterMap (fun f =>
      if f.param.variadic then some (f.binder,m.basis.machine.zero f.param.type) else none)

-- Stored values use their own interface, including formal names and
-- defaults. The runtime address is a different fact, supplied by the
-- evaluated first child in ApplicationAt.callback.
def callback (s : Raw.Universe) (m : Project) (v : Place) (d : Declaration) :=
  d.erased = [] ∧ d.typeInputs = [] ∧ d.externalOrEntry = false ∧
  ∃ f h, Raw.child v.node "callee" = some f ∧
    (prototype s m v f = some h ∨ viaStorage s m v f h) ∧
    d.original = h.head ∧ defaultsOf m h = some d.defaults ∧
    m.basis.calls.inlineAt d.original.key = []

def boundary (s : Raw.Universe) (m : Project) (op : Conversions) : Written.Boundary :=
  fun v tag _ xs =>
    match tag.syntaxData with
    | .application (.callback d _) => callback s m v d
    | form =>
      match callForm form with
      | none => True
      | some c => trials s m op xs c.selection

end Production.Standard.Final.Signatures
