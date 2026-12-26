import RustPrefix

/- Regular files in a finite, stable workspace. Model the successful
   result of walking a tree followed by sorting, plus reported I/O
   failures. A link, aliasing filesystem or changing tree needs its own
   rule. Unsupported input is never a successful empty enumeration. -/
namespace Independent.RustPaths
open Cargo (Bytes Files component)
set_option autoImplicit false

abbrev Parts := List String

def normal (s : String) := component s && (Cargo.ascii s).all (· < 128)

def parts (s : String) : Option Parts := do
  let xs := (s.toList.splitOn '/').map String.ofList
  guard (!xs.isEmpty && xs.all normal)
  return xs

-- Preserve spelling for display and a canonical workspace key for reads.
-- Rust compares components. ParentDir sorts before a normal component,
-- even one beginning with a dot. The empty component is never a name.
structure Path where
  key : Parts
  spelling : String
  address : String
  deriving Repr, BEq

def seed (cwd : Parts) (s : String) : Option Path := do
  let xs := (s.toList.splitOn '/').map String.ofList
  let parents := xs.takeWhile (· == "..")
  let tail := xs.drop parents.length
  guard (cwd.all normal && parents.length ≤ cwd.length && !tail.isEmpty && tail.all normal)
  let address := cwd.take (cwd.length - parents.length) ++ tail
  return ⟨parents.map (fun _ => "") ++ tail,s,String.intercalate "/" address⟩

def extension (name : String) : Option String := do
  let fields := name.splitOn "."
  guard (fields.length ≥ 2 && !(fields.length == 2 && fields.head? == some ""))
  fields.getLast?

structure Scan where
  root : String
  ext : String
  message : String
  deriving Repr, BEq

-- Entry order is not an OS promise. Select complete components below
-- the requested directory. An entry with an extension-like directory
-- name is still a directory, not a selected file.
def relativeFile (dir : Parts) (ext : String) (file : Parts) : Option Parts := do
  guard (dir.isPrefixOf file && dir.length < file.length)
  let last ← file.getLast?
  guard (extension last == some ext)
  return file.drop dir.length

def ordered (a b : Parts) := decide (a ≤ b)
def sortedMatches (dir : Parts) (ext : String) (files : List Parts) :=
  (files.filterMap (relativeFile dir ext)).mergeSort ordered

theorem sorted (xs : List Parts) :
    (xs.mergeSort ordered).Pairwise (fun a b => ordered a b = true) := by
  apply List.pairwise_mergeSort
  · intro a b c hab hbc
    exact decide_eq_true (List.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  · intro a b
    rcases List.le_total a b with h | h <;> simp [ordered,h]

-- Each successful walk includes every match once per occurrence. No
-- fixed directory order or depth bound is needed for the sorted result.
theorem membership (dir : Parts) (ext : String) (xs : List Parts) :
    (sortedMatches dir ext xs).Perm (xs.filterMap (relativeFile dir ext)) :=
  List.mergeSort_perm _ _

theorem enumeration {xs ys : List Parts} (dir : Parts) (ext : String) (p : xs.Perm ys) :
    sortedMatches dir ext xs = sortedMatches dir ext ys := by
  have same := ((membership dir ext xs).trans (p.filterMap (relativeFile dir ext))).trans
    (membership dir ext ys).symm
  apply List.Perm.eq_of_pairwise _ (sorted _) (sorted _) same
  intro a b _ _ hab hba
  exact List.le_antisymm (of_decide_eq_true hab) (of_decide_eq_true hba)

inductive Trouble where
  | openDir | nextEntry | fileType
  deriving Repr, BEq

-- A successful host supplies the regular files and any empty directories.
-- Errors are reported for each attempted recursive walk, before the sort.
structure View where
  directories : List String := []
  failure : Parts → Option Trouble := fun _ => none

structure Tree where
  files : List Parts
  dirs : List Parts

def tree (fs : Files) (view : View) : Option Tree := do
  let files ← fs.mapM (fun f => parts f.1)
  let dirs ← view.directories.mapM parts
  guard (files.eraseDups.length == files.length && dirs.eraseDups.length == dirs.length)
  guard (!files.any fun f =>
    dirs.any (f.isPrefixOf ·) || files.any (fun g => f.length < g.length && f.isPrefixOf g))
  return ⟨files,dirs⟩

def Tree.directory (t : Tree) (dir : Parts) :=
  t.dirs.any (dir.isPrefixOf ·) ||
    t.files.any (fun f => dir.length < f.length && dir.isPrefixOf f)

def discovered (windows : Bool) (dir root tail : Parts) : Path :=
  let sep := if windows then "\\" else "/"
  ⟨root ++ tail, String.intercalate "/" root ++ sep ++ String.intercalate sep tail,
    String.intercalate "/" (dir ++ tail)⟩

inductive Result where
  | failed (message : String) (reason : Trouble)
  | ready (paths : List Path)
  deriving BEq, Repr

-- This combination applies only when sorting follows the walks with no
-- intermediate observation. Equal keys from different walks retain
-- insertion order. Explicit literal paths keep their original separators.
def gather (windows : Bool) (cwd : Parts) (t : Tree) (v : View)
    (base : List Path) : List Scan → Option Result
  | [] => some (.ready (base.mergeSort (fun a b => decide (a.key ≤ b.key))))
  | q :: qs => do
    let root ← parts q.root
    let dir := cwd ++ root
    if !t.directory dir then return .failed q.message .openDir
    if let some problem := v.failure dir then return .failed q.message problem
    let found := (sortedMatches dir q.ext t.files).map (discovered windows dir root)
    gather windows cwd t v (base ++ found) qs

def select (fs : Files) (v : View) (windows : Bool) (cwd seeds : List String)
    (scans : List Scan) : Option Result := do
  guard (cwd.all normal)
  let t ← tree fs v
  let initial ← seeds.mapM (seed cwd)
  gather windows cwd t v initial scans

-- Byte reads happen later, after the associated watch line is written.
def contents (fs : Files) (p : Path) : Option Bytes := Cargo.read fs p.address

end Independent.RustPaths
