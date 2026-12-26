import CargoInputs

namespace Independent.Cargo.Inputs
set_option autoImplicit false

structure IdRef where
  name : String
  release : Option String
  deriving BEq, Repr

structure Locked where
  name : String
  release : String
  -- The bytes of the registry identity are data. Availability and matching
  -- artifact contents are separate requirements on the installed packages.
  checksum : Option String
  edges : List IdRef
  deriving BEq, Repr

def reference (s : String) : Option IdRef := do
  let body ← between "\"" "\"," s
  match body.splitOn " " with
  | [n] => return ⟨n,none⟩
  | [n,v] => return ⟨n,some v⟩
  | _ => none

def record (rows : List String) : Option Locked := do
  let n :: v :: tail := rows | none
  let name ← field "name" n
  let release ← field "version" v
  let _ ← version release
  let (key,rest) ← match tail with
    | "source = \"registry+https://github.com/rust-lang/crates.io-index\"" :: row :: rs =>
      (field "checksum" row).map fun hash => (some hash,rs)
    | _ => some (none,tail)
  if let some hash := key then
    guard (hash.length == 64 && hash.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))
  let edges ← match rest with
    | [] => some []
    | "dependencies = [" :: rs =>
      if rs.getLast? == some "]" then rs.dropLast.mapM reference else none
    | _ => none
  guard (edges.eraseDups.length == edges.length)
  return ⟨name,release,key,edges⟩

def lookup (pkgs : List Locked) (id : IdRef) : Option Locked := do
  let [p] := pkgs.filter (fun r =>
    r.name == id.name && (id.release.isNone || id.release == some r.release)) | none
  return p

def parseLock (bs : Bytes) : Option (List Locked) := do
  let "version = 4" :: "[[package]]" :: rest ← lines bs | none
  let pkgs ← (rest.splitOn "[[package]]").mapM record
  let ids := pkgs.map fun r => (r.name,r.release)
  guard (ids.eraseDups.length == ids.length)
  guard (pkgs.all fun p => p.edges.all fun edge => (lookup pkgs edge).isSome)
  return pkgs

structure Bound where
  requested : Dependency
  resolved : Locked
  deriving BEq, Repr

-- Resolve only edges from this package. Other registry entries with a
-- compatible version do not supersede a selected edge. The full graph
-- remains available to dependency semantics and artifact checks.
def bindRoot (pkg : Package) (pkgs : List Locked) : Option (List Bound) := do
  let [root] := pkgs.filter (·.checksum.isNone) | none
  guard (root.name == pkg.name && root.release == pkg.release)
  let direct ← root.edges.mapM (lookup pkgs)
  let bound ← pkg.dependencies.mapM fun d => do
    let [p] := direct.filter (fun r => r.name == d.name && compatible d.req r.release) | none
    guard p.checksum.isSome
    return Bound.mk d p
  guard (direct.all fun r => bound.any fun b => b.resolved == r)
  return bound

def active (platform : Platform) (deps : List Bound) :=
  deps.filter fun b => b.requested.target.isNone || b.requested.target == some platform

theorem fromEdge (platform : Platform) (deps : List Bound) (b : Bound)
    (used : b ∈ active platform deps) : b ∈ deps ∧
    (b.requested.target.isNone || b.requested.target == some platform) = true :=
  List.mem_filter.mp used

end Independent.Cargo.Inputs
