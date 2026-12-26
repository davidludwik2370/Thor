import ThorJoinPlan

namespace ThorJoinEntry
open ThorJoinPlan

theorem installed : (include_str "../rust/src/driver_plan.rs") = rust := by decide +kernel

-- Argument heads seen by the Rust iterator, before expansion. A separate
-- operand is opaque even when it looks like another compiler option.
def takes (x : String) := x == "--command" || values.contains x
def heads : Bool → List String → List String
  | _, [] => []
  | pending, x::xs =>
    if x == "--" then [] else
    if pending then heads false xs else x :: heads (takes x) xs

theorem operand {f v : String} (flag : takes f) (h : f ≠ "--") (value : v ≠ "--") (xs) :
    heads false (f::v::xs) = f :: heads false xs := by
  simp [heads,flag,h,value]

theorem separator (pre xs : List String) (pending : Bool) :
    heads pending (pre ++ "--"::xs) = heads pending pre := by
  induction pre generalizing pending with
  | nil => simp [heads]
  | cons x xs ih => simp only [List.cons_append,heads,ih]

def source (args : List String) :=
  ((heads false args).find? fun x => !['-'].isPrefixOf x.toList).getD "."
def version (args : List String) := (heads false args).contains "--version"

theorem isolated {f v : String} (flag : f ∈ values) (value : v ≠ "--") (xs) :
    source (f::v::xs) = source xs ∧ version (f::v::xs) = version xs := by
  have list : ∀ x ∈ values, ['-'].isPrefixOf x.toList = true ∧ x ≠ "--version" ∧ x ≠ "--" :=
    by decide +kernel
  obtain ⟨dash,ver,sep⟩ := list f flag
  simp [source,version,operand (show takes f by simp [takes,flag]) sep value,
    dash,Ne.symm ver]

inductive Entry where
  | usage | information | admin | invalid | listing | translate (r : Route)
  deriving DecidableEq, Repr

-- Early dispatch after internal mode selection. Help is decided by the
-- help parser and source queries use the validated effective Odin flags.
def classify (cmd : String) (args flags : List String) (help valid : Bool) : Entry :=
  if version (cmd::args) || cmd == "--capabilities" || help then .information
  else if ["__symbolize","version","root","report","bundle","verify-translation",
           "migrate","new"].contains cmd then .admin
  else match routes.lookup cmd with
    | none => .usage
    | some r => if !valid then .invalid
                else if flags.any (queryFlags.contains ·) then .listing else .translate r

theorem required {cmd args flags help valid r}
    (ok : classify cmd args flags help valid = .translate r) :
    valid = true ∧ version (cmd::args) = false ∧ help = false ∧
    flags.any (queryFlags.contains ·) = false ∧ routes.lookup cmd = some r := by
  unfold classify at ok
  split at ok <;> simp_all
  split at ok <;> simp_all
  split at ok <;> simp_all
  split at ok <;> simp_all
  split at ok <;> simp_all

theorem accounted {cmd args flags help valid r}
    (ok : classify cmd args flags help valid = .translate r) :
    (cmd = "ast" ∧ r = .ast) ∨ ∃ a, cmd = ThorShipPlan.name a ∧ r = route a :=
  exhaust cmd r (required ok).2.2.2.2

end ThorJoinEntry
