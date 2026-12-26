import P3ResourceDelivery

/- The mirror uses physical paths normalized by the environment. Root
   labels are the actual chosen output names. No digest or uniqueness
   assumption is needed to check the shared output namespace. -/
namespace Production.Publication.Mirror
open PartC Resources
open Origins (key)
open Physical (under)
open ThorInput (Bytes)
set_option autoImplicit false

def suffixOf (path root : String) :=
  if path == root then "" else String.ofList (path.toList.drop (key root "").length)

def rebase (path oldBase newBase : String) :=
  if path == oldBase then newBase else key newBase (suffixOf path oldBase)

-- Canonical ancestors of one path are totally ordered. In this order
-- the longest name is the deepest ancestor, including filesystem roots.
def deepest (path : String) (roots : List String) :=
  (roots.filter (under path ·)).foldl (fun best root =>
    if best.length ≤ root.length then root else best) ""

-- Inputs to SdkMirror.plan before it chooses which roots require work.
-- A kept host file contributes its entire shared package. Parameters
-- in discarded host declarations do not trigger a rewrite.
structure Member where
  path : String
  checkedTarget : Bool
  witnessed : Bool
  hostWitness : Bool
  hostKept : Bool

structure Project where
  win : Bool
  host : Bool
  runtime : String
  backend : String
  sdk : Option String
  collections : List String
  shared : List Member
  overlays : Tree

def seeds (p : Project) : List String :=
  let active := p.shared.filter fun m => m.checkedTarget ||
    (m.witnessed && (!p.host || m.hostWitness)) ||
    (p.host && !under m.path p.runtime && m.hostKept)
  let packages := active.map fun m => (Origins.splitPath p.win m.path).1
  let adjacent := if p.host then p.shared.filter fun m =>
    packages.contains (Origins.splitPath p.win m.path).1 else []
  let editing := p.overlays.filter fun e =>
    p.sdk.any (under e.1 ·) || p.shared.any (·.path == e.1)
  ((active ++ adjacent).map Member.path ++ editing.map Prod.fst).eraseDups

def parent (p : Project) (name : String) : Option String :=
  match p.sdk with
  | some root => if under name root then some root else collection
  | none => collection
where
  collection := let r := deepest name p.collections
                if r.isEmpty then none else some r

structure Layout where
  project : Project
  roots : List (String × String)
  changed : List String

def choose (p : Project) (destinations : List (String × String)) : Option Layout := do
  let changed := seeds p
  let roots := ThorFrontDiscovery.ordered (← changed.mapM (parent p)).eraseDups (· ≤ ·)
  guard ((destinations.map Prod.fst) == roots)
  guard ((destinations.map Prod.snd).all (!·.isEmpty))
  let extra := p.overlays.filter fun e => roots.any (under e.1 ·)
  return ⟨p,destinations,(changed ++ extra.map Prod.fst).eraseDups⟩

def output (roots : List (String × String)) (name : String) : Option String := do
  let root := deepest name (roots.map Prod.fst)
  guard (!root.isEmpty)
  return rebase name root (← roots.lookup root)

def backing (p : Project) (name : String) (dir : Bool) :=
  if under name p.runtime && (dir || (suffixOf name p.runtime).toList.contains '/') then
    rebase name p.runtime p.backend
  else name

-- The children of a split directory describe the original directory.
-- At an unsplit directory link its children describe the *backing*
-- directory instead. All descendants then use that same view.
inductive Forest where
  | nil
  | file (leaf : String) (raw : Bytes) (rest : Forest)
  | dir (leaf : String) (children rest : Forest)

def Forest.members : Forest → List (String × Bool)
  | .nil => []
  | .file name _ tail => (name,false)::tail.members
  | .dir name _ tail => (name,true)::tail.members

def component (name : String) : Bool :=
  !name.isEmpty && name != "." && name != ".." && !name.toList.contains '/' && !name.toList.contains '\x00'

-- The resource world lists each immediate entry once in name order.
-- A trailing slash distinguishes directories from files of the same name.
def listing (dir : String) (items : Forest) : Option Dependency := do
  let entries := items.members
  let names := entries.map Prod.fst
  guard (names.all component && names == ThorFrontDiscovery.ordered names.eraseDups (· ≤ ·))
  return .listing dir (entries.map fun e => if e.2 then e.1 ++ "/" else e.1)

inductive Mode where
  | native
  | inspect
  | linked (dest : String)

inductive Choice where
  | skip
  | descend (path : String) (mode : Mode)
  | file (dest path : String)

def select (view : Layout) (active : List (String × String))
    (dir : String) (mode : Mode) (name : String) (folder : Bool) : Option Choice := do
  let full := key dir name
  match mode with
  | .linked dest =>
    if folder then return .descend full (.linked (key dest name))
    return .file (key dest name) full
  | .native =>
    if !["base","core","vendor","shared","bin","lib"].contains name then return .skip
  | .inspect => pure ()
  let p := view.project
  if under full p.runtime && (name.endsWith "_test.odin" || name.endsWith "_test.thor") then
    return .skip
  if view.changed.contains full then return .skip
  if view.changed.any (under · full) then
    guard folder
    return .descend full .inspect
  let dest ← output active full
  let actual := backing p full folder
  if folder then return .descend actual (.linked dest)
  return .file dest actual

def visit (view : Layout) (active : List (String × String))
    (dir : String) (mode : Mode) : Forest → Option Plan
  | .nil => some []
  | .file name bs tail => do
    let pick ← select view active dir mode name false
    let rest ← visit view active dir mode tail
    match pick with
    | .skip => return rest
    | .descend .. => none
    | .file dest path =>
      let pair := Origins.components view.project.win path
      return .link dest pair.1 pair.2 bs :: rest
  | .dir name sub tail => do
    let pick ← select view active dir mode name true
    let rest ← visit view active dir mode tail
    match pick with
    | .skip => return rest
    | .file .. => none
    | .descend path submode =>
      let roster ← listing path sub
      let links ← visit view active path submode sub
      return roster :: (links ++ rest)

-- Insert roots successively. A nested collection not installed yet
-- cannot take over the parent's earlier links.
def project (view : Layout) (inventory : List (String × Forest)) : Option Plan := do
  guard (inventory.map Prod.fst == view.roots.map Prod.fst)
  let work ← view.roots.foldlM (fun (state : List (String × String) × Plan) root => do
    let active := state.1 ++ [root]
    let entries ← inventory.lookup root.1
    let start := if view.project.sdk == some root.1 then Mode.native else Mode.inspect
    let head ← listing root.1 entries
    let rest ← visit view active root.1 start entries
    return (active,state.2 ++ (head::rest))) ([],[])
  return work.2

def replacements (view : Layout) : Option Tree := do
  let edits := view.project.overlays.filter (fun pair => view.changed.contains pair.1)
  edits.mapM fun e => do return (← output view.roots e.1,e.2)

end Production.Publication.Mirror
