import P3GeneralWiring
import P3GeneralCatalog

namespace Production.Standard.General.Source.FileRules
open PartC ThorFrontParse Reference.Surface
set_option autoImplicit false

-- Use the original filename and the end of the package identifier
-- in the selected file. No caller, type substitution, or later
-- expansion can supply a different bounds policy for this occurrence.
def mode (u : Frontend.Unit) : Option Dialect.Source := do
  let kw :: pkg :: semi :: _ := u.pieces | none
  guard (txt kw == "package" && isName pkg && txt semi == ";")
  return Dialect.source u.file.name u.file.raw (finish pkg)

def atSite (active : List Frontend.Unit) (p : Site) : Option Dialect.Source := do
  let u ← Opened.unique active fun u => Origins.key u.file.dir u.file.name == p.1
  guard (p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ u.file.raw.length)
  mode u

-- Preserve exactly the selected files from the source snapshot.
def pages (img : ThorFrontDiscovery.Image) : List ThorFrontDiscovery.Entry → Option (List Frontend.Unit)
  | [] => some []
  | e :: rest => do
    let u ← Frontend.select img e
    return u.toList ++ (← pages img rest)

theorem selected {img files active} (done : pages img files = some active) (u) :
    u ∈ active ↔ u.file ∈ files ∧ Frontend.select img u.file = some (some u) := by
  induction files generalizing active with
  | nil => cases done; simp
  | cons e tail ih =>
    simp only [pages,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
    obtain ⟨first,head,rest,next,rfl⟩ := done
    have here : u ∈ first.toList ↔ u.file = e ∧ Frontend.select img u.file = some (some u) := by
      constructor
      · intro yes
        cases first with
        | none => contradiction
        | some a =>
          obtain rfl : u = a := List.mem_singleton.mp yes
          have eq := (Frontend.original head).1
          exact ⟨eq,by rw [eq]; exact head⟩
      · rintro ⟨atFile,kept⟩
        rw [atFile,head] at kept
        cases kept
        exact List.mem_cons_self
    simp only [List.mem_append,here,ih next,List.mem_cons,or_and_right]

variable {α : Type}

def restrict (active : List Frontend.Unit) (s : Rules α) : Rules α :=
  let fromFile := fun (rules : Occurrence → Option (Fragment α)) (x : Occurrence) =>
    if atSite active x.atSource = some x.source then rules x else none
  ⟨s.compatible,fromFile s.odin,fromFile s.thor⟩

variable {active : List Frontend.Unit} {s : Rules α}
  {tree : Node α} {f : Wiring.Form} {x : Occurrence}

-- The check applies also to unevaluated retained branches.
theorem anchored (connected : Wiring.Connects (restrict active s) f tree) (used : Uses x tree) :
    atSite active x.atSource = some x.source := by
  obtain ⟨_,observed⟩ := everySite (s := restrict active s) (Wiring.ready connected).1 used
  by_cases h : atSite active x.atSource = some x.source
  · exact h
  · simp [lookup,restrict,h] at observed

theorem origin {img files} (done : pages img files = some active)
    (connected : Wiring.Connects (restrict active s) f tree) (used : Uses x tree) :
    ∃ u, u.file ∈ files ∧ Frontend.select img u.file = some (some u) ∧
      Origins.key u.file.dir u.file.name = x.atSource.1 ∧ mode u = some x.source := by
  have hit := anchored connected used
  obtain ⟨u,one,remaining⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,policy⟩ := Option.bind_eq_some_iff.mp remaining
  unfold Opened.unique at one
  split at one
  · rename_i chosen only
    cases one
    have present : u ∈ active.filter (fun u => Origins.key u.file.dir u.file.name == x.atSource.1) := by
      rw [only]; exact List.mem_cons_self
    have inside := List.mem_filter.mp present
    obtain ⟨original,kept⟩ := (selected done u).mp inside.1
    exact ⟨_,original,kept,beq_iff_eq.mp inside.2,policy⟩
  · contradiction

theorem consistent {t : Rules α} {other : Wiring.Form} {body : Node α} {y : Occurrence}
    (a : Wiring.Connects (restrict active s) f tree) (here : Uses x tree)
    (b : Wiring.Connects (restrict active t) other body) (there : Uses y body)
    (same : x.atSource = y.atSource) : x.source = y.source := by
  have actual := anchored a here
  rw [same] at actual
  exact Option.some.inj (actual.symm.trans (anchored b there))

-- The selected rule dictionary is unchanged at every actual source node.
theorem preserves (connected : Wiring.Connects (restrict active s) f tree) :
    overlap (restrict active s) s tree := by
  intro atUse retained
  obtain ⟨g,found⟩ := everySite (s := restrict active s) (Wiring.ready connected).1 retained
  refine ⟨g,g,found,?_,fun _ _ => Iff.rfl,fun _ => rfl⟩
  simpa [lookup,restrict,anchored connected retained] using found

end Production.Standard.General.Source.FileRules
