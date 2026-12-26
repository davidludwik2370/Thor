import P3GeneralSourceContractPorts
import P3GeneralRowCaller

/- Contract obligations use an active declaration even when no runtime
   representation has yet been chosen for its storage. A projection
   may establish an effect check, never the result of execution. -/
namespace Production.Standard.General.Source.Raw.Check.Container
open PartC (Site)
open Sequence.Fold Contracts.Rows
set_option autoImplicit false

-- Take only tokens inside the selected procedure body. The grouping
-- and statement rules use the same byte positions as written clauses.
def block (d : Decl) : Option (List Calls.Node) := do
  let (_,body) ← d.routine
  guard ((header body).kind == "Block")
  let ts := (ThorFrontParse.join d.unit.pieces).filter fun t =>
    body.span.1 ≤ t.pos && ThorFrontParse.finish t ≤ body.span.2
  let ([],[b]) ← ts.foldlM (Calls.group (path d.unit) d.unit.file.raw) ([],[]) | none
  guard (b.text == "{" && b.site == site d.unit body)
  return b.body

def weight (d : Decl) := d.value.span.2 - d.value.span.1 + 2

-- The action language has no ordinary identifier for the builtins.
-- Never let a local, imported or package binding become a primitive.
def reserved := ["append","delete","len","make","true","false","int","bool"]

def freeNames (s : Universe) (a : Catalog.Answers) (h : Linking.Head Ground) : Bool :=
  let params := h.inputs.map (·.name) ++ h.outputs.filterMap (·.binder.map Prod.fst)
  reserved.all fun name => !params.contains name &&
    (Catalog.locate s.project a ⟨h.key.1,name,none,[]⟩).any fun r => (r.scope.lookup name).isNone

structure Rule where
  head : Linking.Head Ground
  api : Contracts.Interface
  clauses : Contracts.Annotation
  summary : Contracts.Summary
  atContract : Site

def read (s : Universe) (a : Catalog.Answers) (key : Site) : Option Rule := do
  let d ← declared s a key
  let tags ← annotations d
  let some cs ← Written.selected key tags | none
  let form ← Contracts.annotation (← tags.contract[1]?)
  let h ← Types.signature s a key
  let i ← Written.signature h
  return ⟨h,i,cs,← Contracts.resolve i cs,form.site⟩

def suitable (d : Contracts.Demand) : Bool :=
  match d.clause.kind with
  | .take => d.destination.isSome
  | .consume | .drain => d.input.shape == .rows && d.destination.isNone
  | _ => false

-- Shape agreement alone would, for example, allow a []bool owner
-- into a []int slot. Check the element at the declared destination.
def payload (h : Linking.Head Ground) (d : Contracts.Demand) : Bool := Id.run do
  let some dst := d.destination | return true
  let some x := h.inputs.find? (·.binder == d.input.binder) | return false
  let some y := h.inputs.find? (·.binder == dst.binder) | return false
  match dst.shape,y.param.type with
  | .emptySlot,.pointer false t
  | .list,.pointer false (.dynamic t)
  | .list,.pointer false (.aggregate "fixed-capacity"
      [("len",.native "int"),("storage",.fixed _ t)]) => return x.param.type == t
  | _,_ => return false

-- Only inputs whose identity is available to the body are projectable.
-- The guards are ordinary local Booleans, independent of the clauses.
def environment (r : Rule) : Option Environment := do
  let h := r.head
  guard (h.outputs.isEmpty || r.api.flag.isSome)
  guard (!(r.summary.demands.isEmpty) && r.summary.demands.all (fun d => suitable d && payload h d))
  guard ((h.inputs.map (·.name)).Nodup && (h.inputs.map (·.binder)).Nodup)
  let mut flags := []
  for f in h.inputs do
    guard (!f.param.variadic && f.param.supplied.isNone && f.param.permission == .inferred)
    if f.param.type == .native "bool" then flags := (f.name,f.binder)::flags
    else
      let p ← Contracts.lookup r.api.inputs f.name
      guard (p.binder == f.binder)
  return ⟨r.api.inputs,flags.reverse,r.api.flag⟩

def compile (r : Rule) (d : Decl) : Option Procedure := do
  let env ← environment r
  let code ← body (weight d) env (lines (← block d))
  return ⟨env,r.head.inputs.map (·.name),r.summary.demands,code,r.atContract,weight d⟩

def project (s : Universe) (a : Catalog.Answers) (key : Site) : Option Procedure := do
  let r ← read s a key
  guard (freeNames s a r.head)
  compile r (← declared s a key)

end Production.Standard.General.Source.Raw.Check.Container
