import P3Mirror

/- Restrict the lowerer's result to material supplied *before* projecting
   unchanged SDK trees. A successful translation does not provide a trace,
   a resource reader, or a ready-made delivered tree. -/
namespace Production.Publication.Mirror
open PartC Resources
set_option autoImplicit false

structure Draft where
  pieces : List Piece
  arguments : List String
  hostTrace : List Effect
  generated : Tree
  sources : Project
  destinations : List (String × String)
  inventory : List (String × Forest)

-- Replacements are installed before the rewritten code and its auxiliary
-- outputs. A rewritten file with the same name supersedes the raw overlay.
def helpers (draft : Draft) (edits : Tree) :=
  let printed := (Delivery.sources draft.pieces ++ draft.generated).map Prod.fst
  draft.generated ++ edits.filter (fun e => !printed.contains e.1)

def lower (draft : Draft) (edits : Tree) (ds : Plan) : Lowered :=
  ⟨draft.pieces,draft.arguments,encode ds,draft.hostTrace,helpers draft edits⟩

def projectDraft (draft : Draft) : Option Lowered := do
  let layout ← choose draft.sources draft.destinations
  let ds ← project layout draft.inventory
  let edits ← replacements layout
  return lower draft edits ds

theorem projected {draft l} :
    projectDraft draft = some l ↔
      ∃ layout ds edits, choose draft.sources draft.destinations = some layout ∧
        project layout draft.inventory = some ds ∧ replacements layout = some edits ∧
        l = lower draft edits ds := by
  simp only [projectDraft,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨view,h,ds,plan,edits,reps,rfl⟩
    exact ⟨_,_,_,h,plan,reps,rfl⟩
  · rintro ⟨view,ds,edits,h,plan,reps,rfl⟩
    exact ⟨_,h,_,plan,_,reps,rfl⟩

def conclude : Answer Draft → Answer Lowered
  | .done d => match projectDraft d with
    | some l => .done l
    | none => .failed "invalid SDK projection"
  | .failed why => .failed why
  | .refused ds => .refused ds
  | .diverged => .diverged

abbrev Planner := Machine Typed Draft Rewrite

def compile (m : Planner) : Machine Typed Lowered Rewrite where
  State := m.State
  enter := m.enter
  kind := m.kind
  step a s := match m.step a s with
    | .next t => .next t
    | .halt y => .halt (conclude y)

theorem forward {m : Planner} {a s y} (actual : Runs m a s y) :
    Runs (compile m) a s (conclude y) := by
  induction actual with
  | halt stop => exact .halt (by simp [compile,stop])
  | next step _ ih => exact .next (by simp [compile,step]) ih

theorem reflectRun {m : Planner} {a s y} (actual : Runs (compile m) a s y) :
    ∃ z, Runs m a s z ∧ conclude z = y := by
  induction actual with
  | halt stop =>
    simp only [compile] at stop
    split at stop <;> cases stop
    exact ⟨_,.halt (by assumption),rfl⟩
  | next step _ ih =>
    obtain ⟨z,ran,rfl⟩ := ih
    simp only [compile] at step
    split at step <;> cases step
    exact ⟨_,.next (by assumption) ran,rfl⟩

-- Includes the case of genuinely unbounded execution with no last step.
theorem sameOutcome (m : Planner) (a : Attempt) (x : Typed) :
    execute (compile m) a x = conclude (execute m a x) := by
  by_cases halts : ∃ y, Runs m a (m.enter a x) y
  · obtain ⟨y,ran⟩ := halts
    rw [reached ran]
    exact reached (forward ran)
  · have no : ¬ ∃ z, Runs (compile m) a ((compile m).enter a x) z := by
      rintro ⟨z,ran⟩
      obtain ⟨_,h,_⟩ := reflectRun ran
      exact halts ⟨_,h⟩
    unfold execute
    rw [dite_eq_right no,dite_eq_right halts]
    rfl

theorem outputIff {m a x l} :
    execute (compile m) a x = .done l ↔
      ∃ draft, execute m a x = .done draft ∧ projectDraft draft = some l := by
  rw [sameOutcome]
  cases execute m a x with
  | done draft => cases h : projectDraft draft <;> simp [conclude,h]
  | refused | failed | diverged => simp [conclude]

-- Readiness of the particular selected links follows from the two
-- actual transitions. No separately supplied manifest is accepted.
theorem delivered {m a x l b}
    (translate : execute (compile m) a x = .done l)
    (publish : execute (emitter assets) a l = .done b) :
    ∃ draft layout ds edits, execute m a x = .done draft ∧
      choose draft.sources draft.destinations = some layout ∧
      project layout draft.inventory = some ds ∧ replacements layout = some edits ∧
      l = lower draft edits ds ∧ ThorShipReads.valid a.platform.resources (journal ds) ∧
      Unique l ds ∧ b = assembled l (visible ds) := by
  obtain ⟨draft,ran,plan⟩ := outputIff.mp translate
  obtain ⟨layout,ds,edits,roots,links,overlays,rfl⟩ := projected.mp plan
  obtain ⟨ds',code,fresh,distinct,bytes⟩ := published.mp publish
  change encode ds = encode ds' at code
  have same := congrArg decode code
  rw [roundTrip,roundTrip] at same
  cases same
  exact ⟨_,_,_,_,ran,roots,links,overlays,rfl,fresh,distinct,bytes⟩

end Production.Publication.Mirror
