import P3CallSteps
import P3Clauses
import P3Companion

/- Discover source packages from the spelling at the import, independently
   of the compiler's dependency graph. The alias stays with the importing
   file. The directory used for the next relative import comes from a
   positive filesystem reply. These need not have the same last component. -/
namespace Production.Standard.Packages
open PartC Calls
open ThorFrontDiscovery (Entry)
set_option autoImplicit false

structure Context where
  lib : Imports.Library
  roots : Imports.Roots
  command : Argv.Command

def context (p : Platform) (i : Origins.Prepared) : Context :=
  ⟨Imports.library p i.root, Imports.collect [] (i.settings p).collections,i.command⟩

-- Lexical normalization is only for the implicit name. Looking up the
-- directory must retain its actual spelling, including "..".
-- List recursion also computes in the kernel for proof witnesses.
def splitPath (path : String) : List String :=
  let (current,done) := path.toList.foldl (fun (part,parts) ch =>
    if ch == '/' then ([],String.ofList part.reverse :: parts)
    else (ch :: part,parts)) (([] : List Char),([] : List String))
  (String.ofList current.reverse :: done).reverse

def components (path : String) (initial : List String := []) : List String :=
  (splitPath path).foldl (fun xs part =>
    if part == "" || part == "." then xs
    else if part == ".." then xs.drop 1 else part::xs) initial

def base (c : Context) (dir path : String) : Option String := do
  let (fromDir,tail) ← match Argv.split ':' path with
    | none => some (dir,path)
    | some (collection,name) => do pure (← c.roots.lookup collection,name)
  guard (!tail.isEmpty)
  let before := if tail.startsWith "/" then [] else components fromDir
  (components tail before).head?

structure Edge where
  path : String
  qualifier : Option String
  wildcard : Bool
  selected : List String
  location : Site

inductive Import where
  | format
  | math
  | intrinsics (key : String)
  | bundled (service : Library.Opening)
  | user (edge : Edge)

def names (tail : List Node) : Option (List String) := do
  if tail.isEmpty then return []
  let slash::xs := tail | none
  guard (slash.text == "/")
  let picks ← (split "," xs).mapM fun part => do
    let [v] := part | none
    guard v.id
    pure v.text
  guard picks.Nodup
  return picks

-- These directories belong to the standard support collection. This
-- inventory is checked against the package sources. Membership does
-- not imply that all exports or their semantics have been modeled.
def installedPaths : List String := [
  "allocsize","app","basic","big","comprehension","debug_memory",
  "debug_memory_trace","eval","format","graph","hash","intrinsics",
  "numeric","optional","parallel","parallel/native","pure","scoped",
  "sequence","sets","shared","temporaries","typeinfo","worker_copy","workers"]

-- Match Imports.resolve, including imports from inside the runtime
-- itself. A project can rebind the name thor to another collection.
def fromRuntime (c : Context) (dir path : String) : Bool :=
  match Argv.split ':' path with
  | some ("thor",suffix) =>
    c.lib.installed.isSome && (c.lib.owned dir || c.roots.lookup "thor" == c.lib.installed) &&
      installedPaths.contains suffix
  | _ => false

def dependency (c : Context) (dir : String) (xs : List Node) : Option Import := do
  let word::head::rest := xs | none
  guard (word.text == "import")
  let (alias,literal,tail) ← if head.text.startsWith "\"" then some (none,head,rest)
    else do
      let next::after := rest | none
      guard (head.id || head.text == "*" || head.text == "_")
      pure (some head.text,next,after)
  let path ← Production.Literal.unquote literal.text
  guard (!path.isEmpty)
  -- Only the installed module supplies the compile-time intrinsic.
  -- A project collection with the same spelling must go through lookup.
  let installed := fromRuntime c dir path
  if path == "thor:intrinsics" && installed then
    let key := alias.getD "intrinsics"
    guard (tail.isEmpty && Node.id (.mk key literal.site []))
    return .intrinsics key
  if installed then
    if let some lib := ([("thor:basic",Library.Package.basic),
        ("thor:format",Library.Package.format)]).lookup path then
      return .bundled (← Library.opening lib (span word.site literal.site) alias (← names tail))
    -- A later source reader may implement this service. Never turn
    -- an unhandled installed module into a missing project binding.
    none
  let dep ← Imports.resolve c.lib c.roots dir path
  match dep with
  | .sdk collection suffix =>
    guard (collection == "core" && alias.isNone && tail.isEmpty)
    if suffix == "math" then return .math
    guard (suffix == "fmt")
    return .format
  | .project (.package target _) =>
    let selected ← names tail
    let wildcard := alias == some "*"
    guard (!wildcard || selected.isEmpty)
    guard (alias != some "_" || !selected.isEmpty)
    let qualifier ← match alias with
      | some "_" => some none
      | some "*" | none => do
        let key ← base c dir path
        guard (Node.id (.mk key literal.site []))
        pure (some key)
      | some k => some (some k)
    return .user ⟨target,qualifier,wildcard,selected,span word.site literal.site⟩
  | _ => none

-- Declaration sites are indexed before resolving any body. In particular,
-- reading an import edge does not require knowing the imported types.
structure Decl where
  symbol : String
  atName : Site
  row : List Node
  rhs : List Node
  callable : Bool
  clauses : Option Contracts.Form
  outcome : Option String

abbrev Index := List (String × Decl)

def index (unit : String) (row : List Node) : Option (String × Decl) := do
  let (clauses,raw) ← Contracts.leading row
  let (row,outcome) ← if clauses.isSome then Contracts.normalized raw else some (raw,none)
  let x::colon::again::rhs := row | none
  guard ((x.id || x.text == "main") && colon.text == ":" && again.text == ":")
  let rhs := match rhs with
    | hash::tag::k::ts => if hash.text == "#" && tag.text == "type" &&
        ["fn","proc"].contains k.text then k::ts else rhs
    | _ => rhs
  let f::_ := rhs | none
  -- A procedure-valued type ends in its signature. A definition has a
  -- final body. A bare fn() on the right needs explicit #type.
  let callable := ["fn","proc"].contains f.text && rhs.getLast?.any (·.text == "{")
  if !callable && f.text == "fn" && rhs.length == 2 then guard (row.length == 7)
  -- A non-callable name can denote a type or a constant. Determine
  -- which after collecting all files and resolving import namespaces.
  guard (callable || x.id)
  guard (clauses.isNone || (f.text == "proc" && x.text != "main"))
  let key := if unit == "main" then x.text else unit ++ "." ++ x.text
  return (x.text,⟨key,x.site,row,rhs,callable,clauses,outcome⟩)

structure Page where
  dir : String
  name : String
  imports : List Edge
  declarations : Index
  fmt : Bool
  weight : Nat
  odinBounds : Bool
  intrinsic : Option String
  source : ThorInput.Bytes
  tags : Attributes.Policies
  services : Library.Scope

-- Only horizontal whitespace may intervene between the end of the
-- package identifier and the migration marker. Inspect original bytes
-- before losing comments. A matching string elsewhere changes nothing.
def marked (raw : ThorInput.Bytes) (afterName : Nat) : Bool :=
  let tail := (raw.drop afterName).dropWhile fun b => b == 32 || b == 9
  let marker := ThorFrontResolve.spelling "/*odin-bounds*/"
  tail.take marker.length == marker

-- File-local constants available before import discovery. The global
-- linking pass checks the declarations again in the full environment.
-- A missing condition means later rules must handle this file. Reading
-- an import from the wrong side of a when is not a usable approximation.
def discoverConstant (weight : Nat) (known : Choice.Constants) (row : Choice.Terms) :=
  match row with
  | x::a::b::rhs =>
    if x.id && a.text == ":" && b.text == ":" && (known.lookup x.text).isNone then
      match (Choice.eval known weight rhs).bind Choice.declare with
      | some v => (x.text,v)::known
      | none => known
    else known
  | _ => known

def collect (weight : Nat) (rows : Choice.Rows) : Nat → Choice.Constants → Choice.Constants
  | 0,known => known
  | n+1,known =>
    let next := rows.foldl (discoverConstant weight) known
    if next.length == known.length then known else collect weight rows n next

def isWhen (row : Choice.Terms) : Bool := row.head?.any (·.text == "when")

def selectFile (weight : Nat) : Nat → Choice.Rows → Option Choice.Rows
  | 0,rows => if rows.any isWhen then none else some rows
  | n+1,rows => do
    if !rows.any isWhen then return rows
    let env := collect weight rows rows.length []
    -- An earlier file-scope when can depend on a constant selected by
    -- a later one. Retry only after selecting at least one whole row.
    let outcomes := rows.map fun row =>
      if isWhen row then Choice.conditional (Choice.eval env weight) weight row
      else none
    guard (outcomes.any Option.isSome)
    let next := (rows.zip outcomes).flatMap (fun (row,hit) => hit.getD [row])
    selectFile weight n next

def readPage (c : Context) (e : Entry) : Option Page := do
  guard ((e.name.endsWith ".thor" || e.name.endsWith ".odin") && e.name.length > 5 &&
    (e.name.dropEnd 5).toString.toList.all Char.isAlpha)
  let path := Origins.key e.dir e.name
  let pkg::rest := split ";" (← tokens path e.raw) | none
  let [tag,unit] := pkg | none
  guard (tag.text == "package" && (unit.text == "main" || unit.id))
  let rows := if rest.getLast?.any List.isEmpty then rest.dropLast else rest
  if e.name.endsWith ".odin" then guard (Companion.supported rows)
  let rows ← selectFile (e.raw.length+1) (e.raw.length+1) rows
  let rows ← Attributes.attach rows
  let labeled ← rows.mapM fun xs => do
    if !xs.head?.any (·.text == "@") then return (xs,none)
    let (attrs,raw) ← Attributes.peel xs {}
    let first::_ := raw | none
    let a := attrs.policy
    if first.text == "import" then
      guard (attrs.contract.isEmpty && a.free.isNone && a.unused.isNone)
    let a := if first.text == "main" then
        match a.unused with | some p => a.bad "attr-unused" p | none => a
      else a
    return (attrs.contract ++ raw,some (first.site,a))
  let (includes,decls) := (labeled.map Prod.fst).partition fun row => row.head?.any fun n => n.text == "import"
  let sources ← includes.mapM (dependency c e.dir)
  let edges := sources.filterMap fun | .user edge => some edge | _ => none
  let services := sources.filterMap fun | .bundled s => some s | _ => none
  let intrinsics := sources.filterMap fun | .intrinsics name => some name | _ => none
  let fmt := sources.any fun | .format => true | _ => false
  -- The ordinary SDK math namespace has no observable initializer in
  -- this model. Admit only an unreferenced, unaliased import. Keep the
  -- original bytes, including the line occupied by that declaration.
  let math := sources.any fun | .math => true | _ => false
  if math then
    let ts ← ThorFrontLex.scan e.raw 0
    guard (!ts.any (fun t => ThorFrontParse.txt t == "math") &&
      !edges.any (·.qualifier == some "math") && !edges.any (·.wildcard))
  guard (intrinsics.length ≤ 1 && !decls.isEmpty &&
    edges.length + intrinsics.length + services.length + (if fmt then 1 else 0) + (if math then 1 else 0) == sources.length)
  let entries ← decls.mapM (index unit.text)
  return ⟨e.dir,unit.text,edges,entries,fmt,e.raw.length+1,
    marked e.raw unit.site.2.2 || c.command.options.any (·.head == "--odin-compatible"),
    intrinsics.head?,e.raw,labeled.filterMap Prod.snd,services⟩

-- Native syntax always selects native bounds, independent of callers,
-- comments, lookup order, directory names and specialization keys.
def page (c : Context) (e : Entry) : Option Page :=
  (readPage c e).map fun info =>
    {info with odinBounds := e.name.endsWith ".odin" || info.odinBounds}

def requests (c : Context) : Physical.Imports := fun e => do
  let src ← page c e
  return src.imports.map (fun d => c.lib.request d.path)

-- Collection mappings are the only extra command settings here. They
-- change lookup. They do not change the target arithmetic or diagnostics.
def admits (p : Platform) (i : Origins.Prepared) :=
  Reference.plain p {i.command with flags := [],options := []} &&
    i.command.options.all (fun f => f.head == "--comptime" && f.operand.any
      (fun mode => ["normal","required","aggressive","override"].contains mode)) &&
    i.command.flags.all (fun f => f == "-debug" || (Argv.collection f).any (fun kv =>
      !kv.1.isEmpty && !kv.2.isEmpty && !["core","base","vendor","thor"].contains kv.1))

abbrev Paths := List (String × String)

def dest (paths : Paths) (edge : Edge) := paths.lookup edge.path

-- Namespace-free and wildcard selection use only the destination's own
-- declarations. Imports are never re-exported through this table.
def exports (pages : List Page) (dir : String) : Index :=
  (pages.filter (·.dir == dir)).flatMap Page.declarations

def expose (edge : Edge) (available : Index) : Option Index := do
  let qualified := match edge.qualifier with
    | none => []
    | some k => available.map fun (name,f) => (k ++ "." ++ name,f)
  let bare ← if edge.wildcard then some available
    else edge.selected.mapM fun name => do pure (name,← available.lookup name)
  return qualified ++ bare

def visible (pages : List Page) (paths : Paths) (s : Page) : Option Index := do
  let here := exports pages s.dir
  let namespaces := s.imports.filterMap Edge.qualifier
  let incoming ← s.imports.mapM fun edge => do
    let dir ← dest paths edge
    let decls := exports pages dir
    guard (!decls.isEmpty)
    expose edge decls
  let names := here ++ incoming.flatten
  let used := s.intrinsic.toList ++ (if s.fmt then ["fmt"] else []) ++ namespaces ++ names.map Prod.fst
  guard (used.Nodup && Library.distinct s.services used)
  return names

end Production.Standard.Packages
