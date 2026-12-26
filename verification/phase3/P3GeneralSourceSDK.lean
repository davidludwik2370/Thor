import P3GeneralSourceDeclarations

/- Ordinary Odin bodies share the source interpretation. The SDK snapshot
   is a tree of canonical files, separate from physical project replies.
   Do not confer a service's behavior on a body by its import spelling. -/
namespace Production.Standard.General.Source.Raw.SDK
open PartC (Platform)
open ThorFrontDiscovery (Entry)
open ThorShipReads (World)
set_option autoImplicit false

structure Bundle where
  context : Packages.Context
  dirs : List String
  extra : Files

def bindings (b : Bundle) (w : World) : World
  | .binding path => if path ∈ b.dirs then some (.resolved path) else w (.binding path)
  | q => w q

theorem installed (b : Bundle) (w : World) {dir} (h : dir ∈ b.dirs) :
    bindings b w (.binding dir) = some (.resolved dir) := by simp [bindings,h]

theorem preserved (b : Bundle) (w : World) {dir} (h : dir ∉ b.dirs) :
    bindings b w (.binding dir) = w (.binding dir) := by simp [bindings,h]

-- An SDK snapshot contains files, not resolutions of filesystem aliases.
-- Decline ambiguous spellings rather than guessing how links were followed.
def canonical (dir : String) : Bool :=
  let parts := Packages.splitPath dir
  (parts.drop 1).all (fun x => x != "" && x != "." && x != "..") &&
    (dir.startsWith "/" || Origins.drive dir)

def roots (p : Platform) (i : Origins.Prepared) : Imports.Roots :=
  ["core","base","vendor"].filterMap fun name =>
    (Origins.builtin p i.command name).map fun dir => (name,dir)

-- Check the original routing before augmenting the catalog. Only a
-- native collection or a relative import in its tree can request more
-- SDK pages. Custom collections continue to require project replies.
structure Paths where
  native : List String := []
  project : List String := []

def edges (c : Packages.Context) (rs : Imports.Roots) (inside : Bool) (fs : Files)
    (start : Paths := {}) : Option Paths :=
  fs.foldlM (fun acc page => do
    let (u,t) := page
    let rows ← items u [] t []
    rows.foldlM (fun a x => do
      let r := header x.item
      if r.kind != "Import" then return a
      let name ← Literal.unquote r.op
      match ← Imports.resolve c.lib c.roots u.file.dir name with
      | .sdk coll sub =>
        let root ← rs.lookup coll
        let target := Origins.absolute c.lib.win root sub
        guard (Physical.under target root && canonical target)
        return {a with native := a.native ++ [target]}
      | .project (.package dir _) =>
        if inside && (Argv.split ':' name).isNone then
          guard (canonical dir && rs.any fun pair => Physical.under dir pair.2)
          return {a with native := a.native ++ [dir]}
        return {a with project := dir :: a.project}
      | .project (.single ..) => none) acc) start

def directory (sdk : PartC.Tree) (win : Bool) (dir : String) : Option (List Entry) := do
  let names := sdk.filterMap fun (key,_) =>
    let (d,n) := Origins.components win key
    if d == dir && n.endsWith ".odin" then some n else none
  guard names.Nodup
  (Physical.names false names).mapM fun n => do
    return ⟨dir,n,← sdk.lookup (Origins.key dir n)⟩

-- Each nonterminal descent selects a new nonempty directory. One unit
-- per file is sufficient even with repeated edges and import cycles.
def visit (img : ThorFrontDiscovery.Image) (sdk : PartC.Tree) (c : Packages.Context) (rs : Imports.Roots)
    (fs : Files) : PartC.Tree → Paths → List String → Files → Option Bundle
  | remaining, paths, seen, extra => do
    let some dir := paths.native.find? (fun d => !seen.contains d) | do
      guard (seen.all fun d => !paths.project.contains d && fs.all (·.1.file.dir != d))
      return ⟨{c with roots := Imports.collect [] (c.roots ++ rs)},seen,extra⟩
    match remaining with
    | [] => none
    | _ :: tail =>
      let es ← directory sdk c.lib.win dir
      let pages ← parse {img with disk := es} es
      guard (!pages.isEmpty)
      let more ← edges c rs true pages paths
      visit img sdk c rs fs tail more (dir :: seen) (extra ++ pages)

def bundle (p : Platform) (i : Origins.Prepared) (fs : Files) : Option Bundle := do
  let c := Packages.context p i
  -- No concrete snapshot is the existing abstract service boundary.
  if p.sdk.isEmpty then return ⟨c,[],[]⟩
  let rs := roots p i
  let paths ← edges c rs false fs
  visit (← config p i) p.sdk c rs fs p.sdk paths [] []

theorem abstractOnly {p : Platform} (abstractSDK : p.sdk = []) (i fs) :
    bundle p i fs = some ⟨Packages.context p i,[],[]⟩ := by simp [bundle,abstractSDK]

end Production.Standard.General.Source.Raw.SDK
