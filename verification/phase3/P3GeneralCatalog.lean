import P3GeneralGuards

namespace Production.Standard.General.Source.Sequence.Fold.Catalog
open PartC Reference.Surface
set_option autoImplicit false

-- A key identifies the original occurrence plus its static substitution.
-- Each group is a disjunction of labels sharing one arm. An enclosing
-- path requires earlier groups to miss and the chosen group to hit.
abbrev Answers := Callee → Option Bool
abbrev Path := List (List Callee × Bool)

def any (answers : Answers) : List Callee → Option Bool
  | [] => some false
  | q :: more => do
    if ← answers q then return true
    any answers more

def active (answers : Answers) : Path → Option Bool
  | [] => some true
  | (keys,want) :: rest => do
    if (← any answers keys) != want then return false
    active answers rest

structure Guarded (α : Type) where
  path : Path
  item : α

-- A prefix supplies positive evidence only. An undecided path never
-- supplies a name or proves absence. At the boundary every path must
-- have been decided, including an earlier miss cutting off its suffix.
def present {α : Type} (answers : Answers) (xs : List (Guarded α)) :=
  xs.filterMap fun x => if active answers x.path == some true then some x.item else none

theorem available {α : Type} {answers xs} {v : α} (mem : v ∈ present answers xs) :
    ∃ p, Guarded.mk p v ∈ xs ∧ active answers p = some true := by
  obtain ⟨⟨p,x⟩,inside,hit⟩ := List.mem_filterMap.mp mem
  simp at hit
  exact ⟨p,hit.2 ▸ inside,hit.1⟩

-- A source package groups files already admitted by file selection.
-- An import identifies its resolved provider and stays in its own file.
-- The directory spelling at the use site determines the implicit
-- qualifier. The resolved package token determines declaration identity.
structure Import where
  owner : Site
  basename : String
  request : Names.Request
  atUse : Site
  selected : List Site
structure File where
  path : String
  entries : List (Guarded Names.Entry)
  imports : List (Guarded Import)
structure Unit where
  path : String
  name : String
  identity : Site
  files : List File
structure Project where
  libraries : Opened.Modules
  units : List Unit

def contents (a : Answers) (p : Unit) : Opened.Module :=
  ⟨p.path,⟨p.name,p.identity,(p.files.flatMap fun f => present a f.entries).filter (·.name != "_")⟩,true⟩

def modules (p : Project) (a : Answers) :=
  p.libraries ++ p.units.map (contents a)

-- Live globals follow Names.expose just like procedures. The import
-- binds a declaration identity. It never reads or snapshots its slot.
def imported (world : Opened.Modules) (i : Import) :
    Option (Names.Package × Names.Request) := do
  let m ← Opened.unique world (·.contents.identity == i.owner)
  if let .all := i.request then guard m.exhaustive
  return ({ m.contents with name := i.basename },i.request)

-- Wildcards reserve public spellings even from inactive arms. Reserve
-- each spelling once per provider. Only active entries reach lookup.
def reserved (p : Project) (i : Names.Package × Names.Request) : List String :=
  match i.2 with
  | .all =>
    let names := p.units.filter (·.identity == i.1.identity) |>.flatMap fun u =>
      u.files.flatMap fun f => f.entries.filterMap fun g =>
        if g.item.visibility == .external && g.item.name != "_" then some g.item.name else none
    names.eraseDups.filter fun name => ((Names.exports i.1).lookup name).isNone
  | _ => []

def frame (es : List Names.Entry) : Names.Frame :=
  es.filterMap fun e => if e.name == "_" then none else some (e.name,.original e)

-- A static guard may be needed to explain a collision on another
-- name. Retain the qualifier and every occurrence of the requested
-- member, including duplicates. Never narrow an unknown wildcard.
def forName (name : String) : Names.Request → Names.Request
  | .selected ns first more =>
    match (first::more).filter (· == name) with
    | [] => .qualified ns
    | n::ns' => .selected ns n ns'
  | r => r

def opening (own : Names.Frame) (imports : List (Names.Package × Names.Request)) :
    Option String → Option Names.Frame
  | none => Names.file own imports
  | some name => do
    let opened ← imports.mapM fun (pkg,r) => Names.expose pkg (forName name r)
    return (own ++ opened.flatten).filter (·.1 == name)

-- Only the file's own declarations collide with that file's imports.
-- File-private names stay local. Check the same two layers and inactive
-- reservations for one spelling during selection and all at finalization.
def scopeWith (p : Project) (a : Answers)
    (u : Unit) (f : File) (focus : Option String) : Option Names.Frame := do
  let keep := fun n => focus.all (· == n)
  let outer := frame ((contents a u).contents.active.filter fun e =>
    e.visibility != .fileOnly && keep e.name)
  guard (outer.map Prod.fst).Nodup
  let imports ← (present a f.imports).mapM (imported (modules p a))
  let inner ← opening (frame (present a f.entries)) imports focus
  guard ((inner.map Prod.fst) ++ (imports.flatMap (reserved p)).filter keep).Nodup
  return inner ++ outer

def scope (p : Project) (a : Answers) (u : Unit) (f : File) :=
  scopeWith p a u f none

def scopeAt (p : Project) (a : Answers) (u : Unit) (f : File) (name : String) :=
  scope p a u f <|> scopeWith p a u f (some name)

theorem completeLookup {p a u f env} (ok : scope p a u f = some env) (name) :
    scopeAt p a u f name = some env := by simp [scopeAt,ok]

-- A cursor into a selected block. The split is BEFORE the whole
-- declaration group when looking up any of its initializers. Parameters,
-- results and iteration binders enter at the beginning of their scope.
-- A constant declaration (including types and local procedures) is
-- visible throughout its block. Its value still needs a finite derivation.
structure Block where
  earlier : List Names.Entry
  later : List Names.Entry
  constants : List Names.Entry

def visible (b : Block) : Option Names.Frame := do
  let here := frame (b.earlier ++ b.constants)
  guard ((here ++ frame b.later).map Prod.fst).Nodup
  return here

structure UseSite where
  atUse : Site
  root : String
  member : Option String
  blocks : List Block := []

def locate (p : Project) (a : Answers)
    (x : UseSite) : Option Origin.NameAt := do
  let (u,f) ← Opened.unique (p.units.flatMap fun u => u.files.map fun f => (u,f))
    (fun pair => pair.2.path == x.atUse.1)
  let inner ← x.blocks.mapM visible
  let file ← scopeAt p a u f x.root
  return ⟨inner.flatten ++ file,x.root,x.member⟩

-- During static selection a provider may itself still have a collision.
-- A first match in that provider is not evidence of a unique declaration.
-- Use the declaration site so a local binder or another module with the
-- same spelling cannot be mistaken for the competing declaration.
def definite (world : Opened.Modules) (d : Names.Entry) :=
  world.all fun m =>
    let peers := m.contents.active.filter fun e => e.name == d.name && e.visibility != .fileOnly
    !peers.any (·.site == d.site) || peers.length == 1

def resolve (p : Project) (a : Answers)
    (x : UseSite) : Option Names.Entry := do
  let ref ← locate p a x
  let world := modules p a
  let entry ← Opened.resolve world ref.scope ref.root ref.selector
  guard (definite world entry)
  return entry

def Complete (p : Project) (a : Answers) (env : Origin.Environment) : Prop :=
  env.modules = modules p a ∧
  (env.modules.map (·.contents.identity)).Nodup ∧
  ((p.units.flatMap (·.files)).map (·.path)).Nodup ∧
  ∀ u ∈ p.units, ∀ f ∈ u.files,
    (∀ e ∈ f.entries, e.item.site.1 = f.path ∧ (active a e.path).isSome) ∧
    (∀ i ∈ f.imports, (active a i.path).isSome) ∧
    (scope p a u f).isSome

theorem bound {p a env x d} (ok : Complete p a env)
    (read : resolve p a x = some d) :
    ∃ y, locate p a x = some y ∧ Origin.lookup env y = some (.original d) := by
  obtain ⟨y,found,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨e,use,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  refine ⟨y,found,?_⟩
  unfold Origin.lookup
  rw [ok.1]
  cases e : y.scope.lookup y.root with
  | none => simp [Opened.resolve,e] at use
  | some b => simp [use]


end Production.Standard.General.Source.Sequence.Fold.Catalog
