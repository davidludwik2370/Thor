import P3GeneralSourceStatements

namespace Production.Standard.General.Source.Raw.Body.Promotion
open PartC (Callee Site)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

structure Base where
  key : Callee
  root : Ground
  steps : Names.Using.Path
  type : Ground

-- Only names and field paths denote a stable receiver. Do not bind
-- the current contents of a cell or re-evaluate an arbitrary call.
def baseAt (c : Context) (env : Lexical) (t : Tree) (xs : Parts (Option Base)) : Option Base := do
  match (header t).kind with
  | "Ident" =>
    let .inr entry ← binding c.src c.answers c.unit t env.frames | none
    if let some (k,ty) := env.types.find? (·.1.1 == entry.site) then return ⟨k,ty,[],ty⟩
    let .promoted select ← env.atUse entry.site | none
    let ⟨k,ty,steps,field⟩ ← select entry.name
    return ⟨k,ty,steps,field⟩
  | "Selector" =>
    let base ← role t xs "expr"
    let n ← child t "field"
    guard ((header t).op == "." && (header n).kind == "Ident")
    let steps ← Types.routeAt env.atUse (site c.unit (← child t "expr")) base.type (header n).name
    let ty ← Types.projectType env.atUse base.type steps
    return {base with steps := base.steps ++ steps,type := ty}
  | "Paren" => role t xs "expr"
  | _ => none

-- A package exports its existing entries. Only a receiver's fields
-- need an additional route back to local storage.
abbrev Introductions := List (Names.Entry × Option Types.Opening)

def introduce (lookup : Types.Lookup) (base : Base) : Option Introductions := do
  let members ← Types.exposed lookup base.type
  let bindings ← Names.Using.insert [] (base.key,base.steps) members
  bindings.mapM fun (name,(key,path)) => do
    let pos ← Types.fieldSite path
    let ty ← Types.projectType lookup base.root path
    return (⟨name,pos,.fileOnly,[]⟩,some ⟨key,base.root,path,ty⟩)

def extend (env : Lexical) (added : Introductions) : Lexical :=
  let fields := added.filterMap fun (e,v) => v.map (fun x => (e,x))
  if fields.isEmpty then env else
  {env with definitions := fun k =>
    match fields.find? (·.1.site == k) with
    | some _ => some (.promoted (fun name =>
        (fields.find? fun (entry,_) => entry.site == k && entry.name == name).map Prod.snd))
    | none => env.definitions k}

-- An opening is atomic, including names that nobody reads. A clash
-- with a later local is reported at its binder. A clash with a name
-- already installed (including a hoisted constant) belongs to the
-- opening. A typed declaration introduces its own binders first.
def checked (frame : Catalog.Block) (origin : Site) (through : Nat)
    (added : Introductions) : Attempt Introductions := do
  let names := added.map Prod.fst
  let full := {frame with earlier := names ++ frame.earlier}
  if (Catalog.visible full).isSome then return added
  let (current,future) := frame.later.partition (·.site.2.1 < through)
  if (Catalog.visible {full with earlier := full.earlier ++ current,later := []}).isNone then
    rejectAt origin
  let some conflict := future.find? (fun v => names.any (·.name == v.name)) | none
  rejectAt conflict.site

theorem completeFrame {frame origin through added result}
    (ok : (checked frame origin through added).run = some (.ok result)) :
    result = added ∧ (Catalog.visible {frame with earlier := result.map Prod.fst ++ frame.earlier}).isSome := by
  unfold checked at ok
  dsimp only at ok
  split at ok
  · have eq : added = result := by cases ok; rfl
    subst result
    exact ⟨rfl,by assumption⟩
  · split at ok
    · cases ok
    · split at ok <;> cases ok

def receiver (env : Lexical) (p : Site) (b : Base) : Attempt Introductions := do
  -- Array coordinates can be embedded in a record. An array itself
  -- is not a record receiver for a statement, parameter or declaration.
  match (Types.receiver b.type).1 with
  | .native .. | .fixed .. | .slice .. | .dynamic .. => rejectAt p
  | _ => introduce env.atUse b

def subject (t : Tree) : Option Tree :=
  Types.ungroup t

-- Only the original exported entries of the selected namespace are
-- visible. A partial SDK catalog cannot justify opening every name.
def namespaceFields (c : Context) (env : Lexical) (x : Tree) : Option Introductions := do
  let use ← useAt c.unit x env.frames
  guard use.member.isNone
  let project := c.src.project
  let ref ← Catalog.locate project c.answers use
  let .namespaceAt key ← ref.scope.lookup use.root | none
  let provider ← Reference.Surface.Opened.unique (Catalog.modules project c.answers)
    (·.contents.identity == key)
  guard provider.exhaustive
  return (Names.exports provider.contents).map fun (_,e) => (e,none)

def one (c : Context) (env : Lexical) (p : Site) (x : Tree)
    (prior : List Names.Entry) : Attempt Introductions := do
  let t ← subject x
  if !["Ident","Selector"].contains (header t).kind then rejectAt p
  if let some b := fold (baseAt c env) t then return ← receiver env p b
  if let some names := namespaceFields c env t then
    -- Opening the same package twice reuses the same declarations.
    -- Two different receivers of the same type still collide.
    return names.filter (fun (e,_) => !prior.contains e)
  if (header t).name == "_" then rejectAt p
  let .inr e ← binding c.src c.answers c.unit t env.frames | none
  if (env.value e.site).isSome then rejectAt p
  match env.atUse e.site with
  | some (.record ..) | some (.target ..) | some (.exact ..) => rejectAt p
  | _ => none

def statement (c : Context) (env : Lexical) (t : Tree) (frame : Catalog.Block) :
    Attempt Introductions := do
  let p := site c.unit t
  unless Features.enabled c.unit do rejectAt p
  let vs ← group t "values"
  guard (!vs.isEmpty)
  -- Resolve each operand in order, so an earlier opening can supply
  -- the next receiver. Install the whole statement only on success.
  vs.foldlM (fun added x => do
    let names := added.map Prod.fst
    let live := extend {env with frames := ⟨names,[],[]⟩ :: env.frames} added
    let next ← one c live p x (names ++ frame.earlier)
    checked frame p t.span.2 (added ++ next)) []

-- Inferred groups open only the first variable. The rest are ordinary
-- locals, in the same scope. A single shared explicit type is different.
def declaration (c : Context) (env : Lexical) (t : Tree) (frame : Catalog.Block)
    (slots : List (Callee × Ground)) : Attempt Introductions := do
  if !(details t).promoted then return []
  let first :: rest ← localNames c.unit t | none
  if first.name == "_" || (!rest.isEmpty && ((header t).wire.roles.lookup "type").isSome) then
    rejectAt first.site
  let (key,ty) :: _ := slots | none
  guard (key.1 == first.site)
  checked frame first.site t.span.2 (← receiver env first.site ⟨key,ty,[],ty⟩)

def parameters (c : Context) (env : Lexical) (proc : Tree) (frame : Catalog.Block) :
    Attempt Introductions := do
  let sig ← child proc "type"
  let fields := children (← child sig "params")
  let selected := fields.filter (fun f => (details f).promoted)
  if selected.isEmpty then return []
  guard (Features.enabled c.unit)
  selected.foldlM (fun opened f => do
    let [n] ← group f "names" | none
    let some (key,ty) := env.types.find? (·.1.1 == site c.unit n) | none
    let fields ← receiver env key.1 ⟨key,ty,[],ty⟩
    checked frame key.1 f.span.2 (opened ++ fields)) []

end Production.Standard.General.Source.Raw.Body.Promotion
