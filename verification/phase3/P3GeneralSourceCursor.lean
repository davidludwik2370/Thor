import P3GeneralSourceCatalog
import P3GeneralLocalWhen

namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

abbrev Substitution := List (String × PartC.Value)

-- Every variable in one declaration becomes visible together. Keep
-- declaration identity and mutability distinct from constant bindings.
def variableGroup : Tree → Bool
  | .node _ _ _ info => info.mutableName

def localNames (u : Frontend.Unit) (t : Tree) := do
  let ns ← binders u t .fileOnly
  return ns.map Binder.entry

-- A type variable nested in an input pattern is a binder in the
-- procedure scope. The constraint of $S/[]$E also introduces E.
def polymorphic : Tree → List Tree
  | t@(.node r xs _ _) =>
    (if r.kind == "PolyType" then [t] else []) ++ xs.flatMap polymorphic

def typeParameter (f : Tree) : Bool :=
  (child f "type").any (fun ty => (header ty).kind == "TypeidType") &&
    (group f "names").any (fun ns => ns.any fun n => (header n).kind == "PolyType")

def parameterNames (u : Frontend.Unit) (f : Tree) : Option (List Names.Entry) := do
  let names ← group f "names"
  names.mapM fun n => do
    guard (["Ident","PolyType"].contains (header n).kind)
    return ⟨(header n).name,site u n,.fileOnly,[]⟩

-- A procedure's arguments and named results are in its surrounding
-- frame. The body can introduce an inner scope of its own.
def procedureFrame (u : Frontend.Unit) (t : Tree) : Option Catalog.Block := do
  let sig ← child t "type"
  let fields ← (children sig).filter (fun f => (header f).kind == "Fields") |>.mapM fun fields =>
    ((children fields).filter (fun f => (header f).kind == "Field")).mapM (parameterNames u)
  let patterns := (children (← child sig "params")).flatMap fun f =>
    (child f "type").toList.flatMap polymorphic
  let vars := patterns.eraseDupsBy (fun l r => (header l).name == (header r).name)
  let entries := vars.map fun n => Names.Entry.mk (header n).name (site u n) .fileOnly []
  return ⟨fields.flatten.flatten ++ entries,[],[]⟩

structure Block where
  layout : LocalWhen.Layout
  variables : List (Catalog.Guarded Names.Entry)
  order : Items

-- Collect each statement list once. A nested block is one statement
-- here. A when arm contributes its statements to the enclosing list.
def block (u : Frontend.Unit) (sub : Substitution) (body : Tree) : Option Block := do
  guard (["Block","Case"].contains (header body).kind)
  let xs ← if (header body).kind == "Case" then do
      let stmts ← group body "body"
      items u sub (ThorFrontParse.build "Block" body.span stmts) []
    else items u sub body []
  let tests ← xs.mapM fun x => do
    if (header x.item).kind == "When" then return [(site u (← child x.item "cond"),sub)]
    if staticSwitch x.item then
      return (x.item :: (← staticCases x.item)).map fun t => (site u t,sub)
    return []
  let keys := tests.flatten
  let entries ← (xs.filter fun x => (header x.item).kind == "Declaration").mapM fun x => do
    let ns ← localNames u x.item
    return (variableGroup x.item,ns.map fun n => Catalog.Guarded.mk x.path n)
  let constants := entries.flatMap fun (isVar,ns) => if isVar then [] else ns
  let vars := entries.flatMap fun (isVar,ns) => if isVar then ns else []
  return ⟨⟨[],keys,constants⟩,vars,xs⟩

-- Test the active path before exposing a statement. The bindings on
-- either side are selected with statement answers. Constants use the
-- independent collection pass, as required for a self-shadowing when.
def cursor (b : Block) (collecting checking : Catalog.Answers) (index : Nat) :
    Option (Tree × Catalog.Block) := do
  let x ← b.order[index]?
  guard (Catalog.active checking x.path == some true)
  guard (b.variables.all fun v => (Catalog.active checking v.path).isSome)
  let vars := Catalog.present checking b.variables
  let before := fun v : Names.Entry => v.site.2.1 < x.item.span.1
  let frame ← LocalWhen.statements b.layout collecting
    (vars.filter before) (vars.filter (fun v => !before v))
  return (x.item,frame)

theorem earlier {b a c i t frame} (ok : cursor b a c i = some (t,frame)) :
    ∀ v, v ∈ frame.earlier ↔ v ∈ b.layout.initial ∨
      (v ∈ Catalog.present c b.variables ∧ v.site.2.1 < t.span.1) := by
  simp only [cursor,LocalWhen.statements,bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨x,_,_,_,_,_,_,⟨_,_,_,_,rfl⟩,rfl,rfl⟩ := ok
  simp

-- Read the spelling from the occurrence. Resolve a selector here only
-- when the root actually names a package. Record and pointer fields
-- have their own projection rule.
def useAt (u : Frontend.Unit) (t : Tree) (blocks : List Catalog.Block) :
    Option Catalog.UseSite := do
  let (name,member) ← if (header t).kind == "Selector" then do
      let rootName ← child t "expr"
      let selector ← child t "field"
      guard ((header selector).kind == "Ident" && (header t).op == ".")
      pure (rootName,some (header selector).name)
    else pure (t,none)
  guard ((header name).kind == "Ident" && (header name).name != "_" &&
    name.span.1 < name.span.2)
  return ⟨site u name,(header name).name,member,blocks⟩

end Production.Standard.General.Source.Raw
