import P3GeneralSourceSelection

/- Use immediate parse children throughout. A global initializer and a
   nested procedure are each a single item in their containing scope. -/
namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

def header : Tree → ThorIndexFrontend.Row
  | .node r _ _ _ => r

def children : Tree → List Tree
  | .node _ xs _ _ => xs

def path (u : Frontend.Unit) := Origins.key u.file.dir u.file.name

def site (u : Frontend.Unit) (t : Tree) : Site := (path u,t.span)

def child (t : Tree) (role : String) : Option Tree := do
  let s ← (header t).wire.roles.lookup role
  Reference.Surface.Opened.unique (children t) (·.span == s)

def group (t : Tree) (key : String) : Option (List Tree) := do
  let spans ← (header t).wire.groups.lookup key
  spans.mapM fun s => Reference.Surface.Opened.unique (children t) (·.span == s)

-- Only a marked switch can splice cases into a declaration scope.
def staticSwitch : Tree → Bool
  | .node r _ fs _ => r.kind == "Switch" &&
      fs.any fun f => f.tag == "CompileSwitch" && f.span == r.span

def staticCases (t : Tree) : Option (List Tree) := do
  guard (staticSwitch t && ((header t).wire.roles.lookup "init").isNone)
  let b ← child t "body"
  guard ((header b).kind == "Block" && (children b).all fun a => (header a).kind == "Case")
  return children b

-- A path is in outer-to-inner order so unreachable inner conditions
-- need no answer. Keep both alternatives until static selection.
abbrev Items := List (Catalog.Guarded Tree)

def listing (u : Frontend.Unit) (instances : List (String × PartC.Value)) :
    Tree → Catalog.Path → Bool → Option Items
  | t@(.node r xs _ _), tests, cases => do
    if r.kind == "Other" && r.op.isEmpty then return []
    if r.kind == "When" then
      let cond ← child t "cond"
      let yes ← child t "body"
      let no := r.wire.roles.lookup "else"
      let key : Callee := (site u cond,instances)
      let branches ← xs.mapM fun x =>
        if x.span == yes.span then listing u instances x (tests ++ [([key],true)]) false
        else if no == some x.span then listing u instances x (tests ++ [([key],false)]) false
        else some []
      return ⟨tests,t⟩ :: branches.flatten
    if staticSwitch t then
      let _ ← staticCases t
      let body ← r.wire.roles.lookup "body"
      let nested ← xs.mapM fun x =>
        if x.span == body then listing u instances x tests true else some []
      return ⟨tests,t⟩ :: nested.flatten
    if cases then
      let arms ← xs.mapM fun x =>
        listing u instances x (tests ++ [([(site u x,instances)],true)]) false
      return arms.flatten
    if ["File","Block","ForeignBlock","Case"].contains r.kind then
      let selected ← if r.kind == "Case" then r.wire.groups.lookup "body" else some []
      let parts ← xs.mapM fun x =>
        if r.kind == "Case" && !selected.contains x.span then some []
        else if r.kind == "ForeignBlock" && (header x).kind != "Block" then some []
        else if (header x).kind == "Block" && r.kind != "ForeignBlock" then
          some [⟨tests,x⟩]
        else listing u instances x tests false
      return parts.flatten
    return [⟨tests,t⟩]

def items (u : Frontend.Unit) (instances : List (String × PartC.Value)) (t : Tree) (path : Catalog.Path) :=
  listing u instances t path false

def visibility (u : Frontend.Unit) (t : Tree) : Option Names.Visibility := do
  let attrs ← group t "attributes"
  let args ← attrs.mapM (group · "elems")
  let privacy := args.flatten.filter fun x =>
    let n := (child x "field").getD x
    (header n).kind == "Ident" && (header n).name == "private"
  match privacy with
  | [] =>
    match u.tags.visibility with
    | none => return .external
    | some true => return .fileOnly
    | some false => return .packageOnly
  | [a] =>
    if (header a).kind == "Ident" then return .packageOnly
    let value ← child a "value"
    let str ← ThorFrontLex.decode (ThorIndexRoute.field u.file.raw value.span)
    match ← Literal.unquote str with
    | "file" => return .fileOnly
    | "package" => return .packageOnly
    | _ => none
  | _ => none

-- Keep the declaration and result ordinal alongside its source name.
-- Resolving a name alone does not make it a procedure or an overload.
structure Binder where
  entry : Names.Entry
  declaration : Tree
  slot : Nat

def binders (u : Frontend.Unit) (t : Tree) (vis : Names.Visibility) : Option (List Binder) := do
  let ns ← group t "names"
  ns.zipIdx.mapM fun (n,k) => do
    let r := header n
    guard (r.kind == "Ident")
    return ⟨⟨r.name,site u n,vis,[]⟩,t,k⟩

def globals (u : Frontend.Unit) (xs : Items) : Option (List (Catalog.Guarded Binder)) := do
  let parts ← xs.mapM fun x => do
    let t := x.item
    if (header t).kind != "Declaration" then return []
    let names ← binders u t (← visibility u t)
    return names.map fun d => Catalog.Guarded.mk x.path d
  return parts.flatten

def request : Tree → Option Names.Request
  | .node r _ _ details => do
    guard (r.kind == "Import")
    let alias := if r.name == "" then none else some r.name
    let members := details.attributes.filterMap fun (key,val) =>
      if key == "member" then some val else none
    if (details.attributes.lookup "wildcard").isSome then
      guard (alias.isNone && members.isEmpty)
      return .all
    match members with
    | [] => return .qualified alias
    | first :: rest => return .selected alias first rest

end Production.Standard.General.Source.Raw
