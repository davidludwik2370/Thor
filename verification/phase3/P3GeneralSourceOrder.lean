import P3GeneralSourceReview

/- The native order at Odin 8169255 (import_graph_node_cmp and
   entity_source_order_cmp). Choose the least path among *currently*
   ready user packages. Sorting an entire ready layer at a time would
   move the newly eligible importer past unrelated packages. -/
namespace Production.Standard.General.Source.Raw.Startup
open Sequence.Fold Check
set_option autoImplicit false

abbrev Edges := List (String × String)

def schedule (arcs : Edges) : Nat → List String → Option (List String)
  | _, [] => some []
  | 0, _ :: _ => none
  | n+1, left@(_ :: _) => do
    let eligible := left.filter fun x =>
      !arcs.any (fun e => e.1 == x && left.contains e.2)
    let next ← eligible.min?
    return next :: (← schedule arcs n (left.erase next))

-- Constrain the entire dependency graph, including components without
-- hooks. Missing dependencies or an incomplete permutation are gaps.
def route (arcs : Edges) (dirs : List String) : Option (List String) := do
  let xs ← schedule arcs dirs.length dirs
  guard (xs.Nodup && dirs.Nodup && xs.length == dirs.length && dirs.all xs.contains)
  guard (arcs.all fun e => xs.contains e.1 && xs.contains e.2 && xs.idxOf e.2 < xs.idxOf e.1)
  return xs

theorem precedence {arcs dirs xs} (ok : route arcs dirs = some xs) :
    xs.Nodup ∧ (∀ p ∈ dirs, p ∈ xs) ∧
    ∀ e ∈ arcs, e.1 ∈ xs ∧ e.2 ∈ xs ∧ xs.idxOf e.2 < xs.idxOf e.1 := by
  simp only [route,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,a,_,b,rfl⟩ := ok
  simp [guard,List.all_eq_true,and_assoc] at a b
  exact ⟨a.1,a.2.2.2,fun e => b e.1 e.2⟩

variable {s : Universe} {cmd : Argv.Command}

def rank (s : Universe) (dirs : List String) (file : String) :=
  match s.files.find? (fun f => path f.1 == file) with
  | none => dirs.length
  | some f => dirs.idxOf f.1.file.dir

def beforeSite (s : Universe) (dirs : List String) (x y : PartC.Site) :=
  let i := rank s dirs x.1
  let j := rank s dirs y.1
  decide (i < j) || (i == j && (decide (x.1 < y.1) ||
    (x.1 == y.1 && decide (x.2.1 ≤ y.2.1))))

def before (dirs : List String) (x y : Member s cmd) :=
  beforeSite s dirs x.key y.key

def arrange (a : Catalog.Answers) (ms : Members s cmd) : Option (Members s cmd) := do
  let paths ← route (Body.dependencies s.project a) (s.project.units.map Catalog.Unit.path)
  guard (ms.all fun m => rank s paths m.key.1 < paths.length)
  return ms.mergeSort (before paths)

theorem permutation {a} {ms xs : Members s cmd} (ok : arrange a ms = some xs) :
    xs.Perm ms := by
  simp only [arrange,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  exact List.mergeSort_perm _ _

def collect (hook : Hook) (ms : Members s cmd) :=
  (ms.filter (fun m => m.tags.hooks == [hook])).map (fun m => ((m.key,[]) : PartC.Callee))

theorem exactly {a} {ms xs : Members s cmd} (ok : arrange a ms = some xs) (h k) :
    k ∈ collect h xs ↔ ∃ m ∈ ms, m.tags.hooks = [h] ∧ (m.key,[]) = k := by
  simp only [collect,List.mem_map,List.mem_filter,(permutation ok).mem_iff,beq_iff_eq,and_assoc]

theorem once {a} {ms xs : Members s cmd} (ok : arrange a ms = some xs)
    (keys : (ms.map Member.key).Nodup) (h) : (collect h xs).Nodup := by
  have passed := ((permutation ok).map Member.key).nodup_iff.mpr keys
  have filtered := (List.filter_sublist (p := fun m : Member s cmd =>
    m.tags.hooks == [h]) (l := xs)).map Member.key
  have one := passed.sublist filtered
  simpa [List.Nodup,List.pairwise_map,collect,ne_eq] using one

end Production.Standard.General.Source.Raw.Startup
