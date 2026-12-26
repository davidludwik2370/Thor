import P3GeneralNames
import P3PackageSyntax

/- The package catalogue is an input to name resolution. A projected SDK
   catalogue can support explicit lookups but never establishes a complete
   wildcard binding. The site keys below denote library identities, not
   offsets into a user file. -/
namespace Production.Standard.General.Reference.Surface.Opened
open PartC
set_option autoImplicit false

structure Module where
  path : String
  contents : Names.Package
  exhaustive : Bool

abbrev Modules := List Module

def projection (path name : String) (symbols : List String) : Module :=
  let keys := symbols.map fun n => Names.Entry.mk n (path ++ "/" ++ n,0,0) .external []
  ⟨path,⟨name,(path,0,0),keys⟩,false⟩

def core : Modules := [
  projection "core:fmt" "fmt" ["print","println","eprint","eprintln"],
  projection "core:strings" "strings" ["has_prefix","has_suffix","clone"],
  projection "core:slice" "slice" ["reverse","clone","sort_by"],
  projection "core:math" "math" ["sqrt","min","max"],
  projection "core:time" "time" ["Duration","Nanosecond","Microsecond",
    "Millisecond","Second","Minute","Hour","MIN_DURATION","MAX_DURATION","duration_seconds"],
  projection "base:intrinsics" "intrinsics" ["type_is_numeric"],
  {projection "thor:intrinsics" "intrinsics" ["result_type_of"] with exhaustive := true},
  projection "thor:big" "big" ["Integer","Rational","Error","parse_integer","parse_rational","parse_fraction",
    "to_string","clone","destroy","is_zero","equal","fraction","set_fraction",
    "try_set_fraction","numerator","denominator"],
  projection "thor:pure" "pure" ["clone"],
  projection "thor:format" "format" (Library.Package.format.members ++
    ["format_spec","add_big_formatters","destroy_formatter_registry"]),
  {projection "thor:basic" "basic" Library.Package.basic.members with exhaustive := true}]

-- A matching spelling can denote a project package if the collection
-- has been rebound. A Thor service also needs the installed runtime.
def authorized (ctx : Packages.Context) (path : String) : Bool :=
  match Argv.split ':' path with
  | some ("thor",part) => Packages.installedPaths.contains part && ctx.lib.installed.isSome &&
    ctx.roots.lookup "thor" == ctx.lib.installed
  | some (root,_) => ["core","base"].contains root && (ctx.roots.lookup root).isNone
  | none => false

def available (ctx : Packages.Context) :=
  core.filter fun m => authorized ctx m.path

theorem provenance {ctx m} (admitted : m ∈ available ctx) :
    m ∈ core ∧ authorized ctx m.path :=
  List.mem_filter.mp admitted

theorem installed {ctx path part}
    (thor : Argv.split ':' path = some ("thor",part))
    (ok : authorized ctx path) :
    ctx.lib.installed.isSome ∧ ctx.roots.lookup "thor" = ctx.lib.installed := by
  simp [authorized,thor] at ok
  exact ⟨ok.1.2,ok.2⟩

def unique {α} (items : List α) (p : α → Bool) : Option α := do
  let [x] := items.filter p | none
  return x

def request (available : Modules) (ts : List Calls.Node) :
    Option (Names.Package × Names.Request) := do
  let kw::head::rest := ts | none
  guard (kw.text == "import")
  let (alias,literal,tail) ← if head.text.startsWith "\"" then some (none,head,rest)
    else do
      let next::xs := rest | none
      guard (head.id || ["_","*","fmt"].contains head.text)
      pure (some head.text,next,xs)
  let path ← Production.Literal.unquote literal.text
  let m ← unique available (·.path == path)
  let selected ← Packages.names tail
  if alias == some "*" then
    guard (selected.isEmpty && m.exhaustive)
    return (m.contents,.all)
  match selected with
  | first::more => return (m.contents,.selected alias first more)
  | [] =>
    guard (alias != some "_")
    return (m.contents,.qualified alias)

def file (available : Modules) (rows : List (List Calls.Node)) : Option Names.Frame := do
  let reqs ← rows.mapM (request available)
  Names.file [] reqs

-- Preserve declaration identities through both qualified and direct lookup.
def resolve (available : Modules) (scope : Names.Frame) (root : String)
    (member : Option String) : Option Names.Entry := do
  match ← scope.lookup root,member with
  | .namespaceAt loc,some field =>
    let m ← unique available (·.contents.identity == loc)
    (Names.exports m.contents).lookup field
  | .original decl,none => return decl
  | _,_ => none

theorem publicMember {available scope root member e}
    (ok : resolve available scope root (some member) = some e) :
    ∃ m ∈ available, e ∈ m.contents.active ∧ e.name = member ∧ e.visibility = .external := by
  unfold resolve at ok
  obtain ⟨b,_,found⟩ := Option.bind_eq_some_iff.mp ok
  cases b with
  | original _ => contradiction
  | namespaceAt loc =>
    obtain ⟨m,picked,seen⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨before,after,pos,_⟩ := List.lookup_eq_some_iff.mp seen
    have entry : (member,e) ∈ Names.exports m.contents := by rw [pos]; simp
    refine ⟨m,?_,Names.visible entry⟩
    unfold unique at picked
    split at picked
    · rename_i x only
      cases picked
      have inside : m ∈ available.filter (·.contents.identity == loc) := by simp [only]
      exact (List.mem_filter.mp inside).1
    · contradiction

theorem uniqueFrame {available rows frame} (ok : file available rows = some frame) :
    (frame.map Prod.fst).Nodup := by
  obtain ⟨_,_,installed⟩ := Option.bind_eq_some_iff.mp ok
  exact Names.distinct installed

end Production.Standard.General.Reference.Surface.Opened
