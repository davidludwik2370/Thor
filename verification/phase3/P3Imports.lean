import P3Input
import P3Frontend
import P3Literal

/- Project discovery visits ordinary Import nodes in file order, including
   ones after declarations. An unshadowed Odin SDK import is resolved on
   the SDK side, not enumerated again as user source. Foreign imports do
   not contribute package edges. -/
namespace Production.Imports
open ThorFrontDiscovery (Entry Image)
open PartC (Platform)
set_option autoImplicit false

abbrev Roots := List (String × String)

-- The original argv remains in the request. For lookup the last
-- flag is already at the front, followed by earlier flags and defaults.
def collect : List String → Roots → Roots
  | _, [] => []
  | seen, item::tail =>
    if item.1 ∈ seen then collect seen tail
    else item :: collect (item.1::seen) tail

theorem avoids {name : String} {seen} (used : name ∈ seen) (rs) :
    name ∉ (collect seen rs).map Prod.fst := by
  induction rs generalizing seen with
  | nil => simp [collect]
  | cons pair more ih =>
    rw [collect]
    split
    · exact ih used
    · rename_i new
      have ne : name ≠ pair.1 := fun eq => new (eq ▸ used)
      simp [ne,ih (List.mem_cons_of_mem pair.1 used)]

theorem distinct (rs seen) : ((collect seen rs).map Prod.fst).Nodup := by
  induction rs generalizing seen with
  | nil => exact List.nodup_nil
  | cons pair more ih =>
    rw [collect]
    split
    · exact ih _
    · exact List.nodup_cons.mpr ⟨avoids List.mem_cons_self more,ih _⟩

theorem retained {k : String} {seen} (fresh : k ∉ seen) (rs) :
    (collect seen rs).lookup k = rs.lookup k := by
  induction rs generalizing seen with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨name,dir⟩ := head
    by_cases eq : k = name
    · subst k; simp [collect,fresh]
    · rw [collect]
      have cmp : (k == name) = false := beq_eq_false_iff_ne.mpr eq
      split
      · simp [List.lookup,cmp,ih fresh]
      · simp [List.lookup,cmp,ih (show k ∉ name::seen from by simp [eq,fresh])]

def setup (req : ThorShipInput.Request) :=
  (ThorShipInput.config req).map fun img => {img with collections := collect [] img.collections}

theorem lookup {req img} (h : setup req = some img) (name : String) :
    img.collections.lookup name = req.collections.lookup name ∧
    (img.collections.map Prod.fst).Nodup ∧ img.overlay = req.overlays := by
  obtain ⟨base,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,pairs,overlays⟩ := ThorShipInput.policy ok
  exact ⟨by simp [pairs,retained (show name ∉ ([] : List String) by simp)],distinct _ _,overlays⟩

structure Library where
  win : Bool
  installed : Option String
  entry : Physical.Request

def library (p : Platform) (entry : Physical.Request) : Library :=
  ⟨p.host.1 == "windows", match p.resources (.tool "thor/runtime") with
    | some (.resolved dir) => some dir
    | _ => none, entry⟩

def Library.owned (lib : Library) (path : String) :=
  lib.installed.any fun rt => Physical.under path rt

def Library.request (lib : Library) (path : String) : Physical.Request :=
  let direct := match lib.entry with
    | .package dir _ => some dir
    | .single _ _ => none
  match lib.installed with
  | none => .package path .entry
  | some root => .package path (.imported root direct)

inductive Dependency where
  | project (query : Physical.Request)
  | sdk (collection suffix : String)
  deriving DecidableEq

def Dependency.work : Dependency → Option Physical.Request
  | .project request => some request
  | .sdk _ _ => none

def resolve (lib : Library) (roots : Roots) (dir path : String) : Option Dependency := do
  let some (name,rest) := Argv.split ':' path |
    return .project (lib.request (Origins.absolute lib.win dir path))
  let base := if name == "thor" && lib.owned dir then lib.installed else roots.lookup name
  match base with
  | some root => return .project (lib.request (Origins.absolute lib.win root rest))
  | none =>
    guard (name ∈ ["core","base","vendor"])
    return .sdk name rest

def imports (lib : Library) (img : Image) (e : Entry) : Option (List Dependency) := do
  let some u ← Frontend.select img e | return []
  let p ← Frontend.packet u false
  let rows := p.input.raw.filter (fun r => r.kind == "Import")
  rows.mapM fun r => do resolve lib img.collections e.dir (← Literal.unquote r.op)

def queue (lib : Library) (img : Image) : Physical.Imports := fun e =>
  (imports lib img e).map (·.filterMap Dependency.work)

theorem excluded {lib img e}
    (off : PartC.choose (ThorC1ScanBoundary.Physical.config img) img.testing e = some false) :
    queue lib img e = some [] := by simp [queue,imports,Frontend.skip img e off]

theorem member {lib img e qs} (h : queue lib img e = some qs) (q) :
    q ∈ qs ↔ ∃ ds, imports lib img e = some ds ∧ Dependency.project q ∈ ds := by
  obtain ⟨ds,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [List.mem_filterMap,ok,Option.some.injEq,exists_eq_left']
  constructor
  · rintro ⟨_|_,mem,eq⟩
    · cases eq; exact mem
    · contradiction
  · exact fun mem => ⟨_,mem,rfl⟩

end Production.Imports
