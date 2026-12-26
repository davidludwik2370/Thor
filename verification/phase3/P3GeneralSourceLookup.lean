import P3GeneralSourceCursor

namespace Production.Standard.General.Source.Raw
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

-- The two passes may see different bindings at a local when. These are
-- the static results at this substitution. No runtime branch supplies one.
structure Selection where
  sub : Substitution
  global : Catalog.Answers
  collecting : Catalog.Answers
  checking : Catalog.Answers

def rangeNames (u : Frontend.Unit) (t : Tree) : Option (List Names.Entry) := do
  let ns ← group t "bindings"
  ns.mapM fun n => do
    let binder := (child n "field").getD n
    let name ← if (header binder).kind == "Unary" && (header binder).op == "&" then do
        let [x] := children binder | none
        pure x
      else pure binder
    guard ((header name).kind == "Ident")
    return ⟨(header name).name,site u name,.fileOnly,[]⟩

-- The initializer belongs to the surrounding cursor. The range
-- expression also precedes the introduction of the iteration variables.
def controlFrame (u : Frontend.Unit) (t next : Tree) : Option Catalog.Block := do
  let init ← if let some sp := (header t).wire.roles.lookup "init" then do
      let start ← child t "init"
      if sp != next.span && (header start).kind == "Declaration" then localNames u start
      else pure []
    else pure []
  let ns ← if (header t).kind == "Range" &&
      (header t).wire.roles.lookup "body" == some next.span then rangeNames u t else pure []
  return ⟨init ++ ns,[],[]⟩

abbrev Frames := List Catalog.Block

-- Files and statement lists are addressed in lexical collection order.
-- All other indices refer to the immediate parse children. A path is
-- a question about syntax. It supplies no declarations or answer.
def step (u : Frontend.Unit) (sel : Selection) (t : Tree) (outer : Frames) (i : Nat) :
    Option (Tree × Frames) := do
  let kind := (header t).kind
  if kind == "File" then
    let xs ← items u [] t []
    let x ← xs[i]?
    guard (Catalog.active sel.global x.path == some true)
    return (x.item,outer)
  if kind == "Block" || kind == "Case" then
    let b ← block u sel.sub t
    let (selected,here) ← cursor b sel.collecting sel.checking i
    return (selected,here::outer)
  let next ← (children t)[i]?
  if kind == "Procedure" then
    guard ((header t).wire.roles.lookup "body" == some next.span)
    return (next,(← procedureFrame u t)::outer)
  if staticSwitch t then
    guard ((header t).wire.roles.lookup "expr" == some next.span)
    return (next,outer)
  if ["If","For","Range","Switch"].contains kind then
    return (next,(← controlFrame u t next)::outer)
  -- Traverse a guard through this node only. Arms are reached through
  -- their containing list, where the active-path check is mandatory.
  if kind == "When" then
    guard ((header t).wire.roles.lookup "cond" == some next.span)
  else if kind == "Declaration" then
    guard (((header t).wire.groups.lookup "values").any (·.contains next.span))
  else if kind == "Selector" then
    guard ((header t).wire.roles.lookup "expr" == some next.span)
  else
    guard (ThorFrontSyntax.passive.contains kind &&
      !["Fields","Field","Attribute","Using","Import","ForeignImport","ForeignBlock",
        "CompileSwitch","CompileSwitchExpr","Comprehension","ComprehensionBody"].contains kind)
  return (next,outer)

def descend (u : Frontend.Unit) (sel : Selection) : Tree → Frames → List Nat →
    Option (Tree × Frames)
  | t,bs,[] => some (t,bs)
  | t,bs,i::rest => do
    let (n,inside) ← step u sel t bs i
    descend u sel n inside rest

def use (fs : Files) (sel : Selection) (file : String) (indices : List Nat) :
    Option Catalog.UseSite := do
  let (u,t) ← Reference.Surface.Opened.unique fs (fun f => path f.1 == file)
  let (x,scope) ← descend u sel t [] indices
  useAt u x scope

def identify (s : Universe) (sel : Selection) (file : String) (indices : List Nat) :=
  (use s.files sel file indices).bind (resolve s sel.global)

theorem splitPath {u sel t bs pre rest} :
    descend u sel t bs (pre ++ rest) =
    (descend u sel t bs pre).bind (fun (x,frames) => descend u sel x frames rest) := by
  induction pre generalizing t bs with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append,descend,bind,Option.bind_assoc]
    rw [show (fun pair : Tree × Frames => descend u sel pair.1 pair.2 (is ++ rest)) =
      fun pair => (descend u sel pair.1 pair.2 is).bind
        (fun (x,frames) => descend u sel x frames rest) from funext (fun _ => ih)]

theorem identified {s sel file indices d} {env : Origin.Environment}
    (hit : identify s sel file indices = some d)
    (fixed : env.modules = Catalog.modules s.project sel.global) :
    Catalog.Complete s.project sel.global env ∧
      ∃ x y, use s.files sel file indices = some x ∧
        Catalog.locate s.project sel.global x = some y ∧ Origin.lookup env y = some (.original d) := by
  obtain ⟨x,whereAt,decl⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ok,y,pos,found⟩ := located decl fixed
  exact ⟨ok,x,y,whereAt,pos,found⟩

end Production.Standard.General.Source.Raw
