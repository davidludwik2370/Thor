import P3GeneralSourcePorts

namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

namespace Specialization
def interface (c : CallbackBinding) :=
  let params := c.parameters.map fun (n,k) => pack [n,source k]
  let outputs := c.results.map fun r => match r with
    | some (n,k) => pack [n,source k]
    | none => ""
  let context := c.instanceKey.map fun (k,v) => pack [k,v.ty,toString v.bits]
  pack [pack context,(c.target.map source).getD "",toString c.pureFn,pack params,pack outputs,pack (c.defaults.map source)]

def substitution (x : Specialization) : Option Substitution := do
  let ts ← x.types.mapM fun (p,t) => do
    return ("$" ++ source p,PartC.Value.mk (← label t) [] [])
  let cs := x.fixed.map fun (p,d) => ("@" ++ source p,PartC.Value.mk (interface d) [] [])
  let vs := x.values.map fun (p,v) => ("%" ++ source p,v)
  -- A monomorphic call with only runtime values needs no instance.
  guard (!ts.isEmpty || !vs.isEmpty || x.fixed.any (fun p => p.2.target.isSome))
  let entries : Substitution := ts ++ cs ++ vs
  guard (entries.map Prod.fst).Nodup
  return entries

end Specialization

namespace Types
def formals (sig : Tree) : Option (List Tree) := do
  let ps ← child sig "params"
  guard ((header ps).kind == "Fields" && (children ps).all (fun f => (header f).kind == "Field"))
  return children ps

def fieldNames (f : Tree) : Option (List String) := do
  let ns ← group f "names"
  if ns.isEmpty then return ["_"]
  ns.mapM fun n => do
    guard (["Ident","PolyType"].contains (header n).kind)
    return (header n).name

def inlineLiteral (f : Tree) : Option Tree := do
  let x ← ungroup (← child f "default")
  guard (writtenProcedure x)
  return x

-- Compute dependency uses, excluding labels and binders. A local's
-- initializer still refers to the preceding scope. A block does not
-- export its new binders to its siblings.
def identifiers := fold (α := List Tree) fun t cs =>
  let names := fun (x : Tree) => ((group x "names").getD []).map fun n => (header n).name
  let exceptNames := fun (exclude : List Tree) => cs.flatMap fun (sp,refs) =>
    if exclude.any (·.span == sp.span) then [] else refs
  match (header t).kind with
  | "Ident" => [t]
  | "Field" | "Declaration" => exceptNames ((group t "names").getD [])
  | "Selector" => exceptNames (child t "field").toList
  | "FieldValue" => exceptNames (child t "field").toList
  | "Block" =>
    let step := fun (acc : List String × List Tree) (entry : Tree × List Tree) =>
      let newNames := if (header entry.1).kind == "Declaration" then names entry.1 else []
      (newNames ++ acc.1, acc.2 ++ entry.2.filter fun n => !acc.1.contains (header n).name)
    (cs.foldl step ([],[])).2
  | "Procedure" =>
    let sig := (child t "type").toList
    let locals := sig.flatMap fun q => (children q).flatMap fun fs => (children fs).flatMap names
    cs.flatMap fun (sp,refs) =>
      if (child t "body").any (·.span == sp.span) then refs.filter (fun n => !locals.contains (header n).name)
      else refs
  | _ => cs.flatMap Prod.snd

def lifted (sig lit : Tree) : Bool := Id.run do
  let some ty := child lit "type" | return false
  if hasPoly ty then return true
  let some fs := formals sig | return false
  let names := (fs.takeWhile (·.span.1 < lit.span.1)).flatMap fun f =>
    (((group f "names").getD []).filter (fun n => (header n).kind == "PolyType") ++
      (child f "type").toList.flatMap polymorphic).map fun n => (header n).name
  return (identifiers ty).any fun n => names.contains (header n).name

-- Never delay an arbitrary anonymous body, including a literal in
-- an argument or a procedure nested inside the default's own body.
def inlineParent (s : Universe) (a : Catalog.Answers) (d : Decl) : Option Decl := do
  guard ((header d.binder.declaration).kind == "Procedure")
  (declarations s).findSome? fun k => do
    guard (k.1 == d.binder.entry.site.1)
    let owner ← declared s a k
    guard ((header owner.binder.declaration).kind != "Procedure")
    let (sig,_) ← owner.routine
    guard (hasPoly sig)
    guard ((← formals sig).any fun f =>
      (inlineLiteral f).any fun x => site owner.unit x == d.binder.entry.site && lifted sig x)
    return owner

-- Signature restrictions hold even on an override. References to
-- earlier compile-time parameters must be inferable at the helper's
-- input boundary. The helper cannot close over a runtime parameter.
def inlineFault (u : Frontend.Unit) (sig : Tree) : Option Tree := do
  let mut runtime := []
  let mut witnesses := []
  for f in ← formals sig do
    if let some lit := inlineLiteral f then
      let ty ← child lit "type"
      let ps ← child ty "params"
      if hasPoly ty && ((child f "type").isNone || (path u).endsWith ".odin") then return ty
      if let some res := child ty "results" then
        if let some new := (polymorphic res).head? then return new
      let mentions := (identifiers ps).map fun n => (header n).name
      for ref in identifiers lit do
        let name := (header ref).name
        if runtime.contains name then return ref
        if witnesses.contains name && (!mentions.contains name || (path u).endsWith ".odin") then return ref
    for n in (← group f "names") ++ (child f "type").toList.flatMap polymorphic do
      let h := header n
      if h.name == "_" then continue
      if h.kind == "PolyType" then witnesses := h.name :: witnesses
      else runtime := h.name :: runtime
  none

-- For any placed argument pack, only an absent position can
-- introduce a fill. The body demand carries exactly the same source
-- site and substitution as the value. The ordinary anonymous case
-- already has its own mandatory declaration check.
def chooseDefault (omitted : Bool) (atDecl : Site) (helper : Linking.Head Ground)
    (spec : Specialization) : Option (Option Item × List Mention) := do
  if !omitted then return (none,[])
  if spec.types.isEmpty && spec.values.isEmpty then
    return (some (.callback (some (atDecl,[]))),[])
  let key := (atDecl,← spec.substitution)
  let head := {helper with key}
  let request : Direct := {
    atCall := atDecl, atName := atDecl, head, written := [],
    omitted := [], selection := some spec }
  return (some (.callback (some key)),[⟨atDecl,head,[],some request⟩])

end Types
end Production.Standard.General.Source.Raw
