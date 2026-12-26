import P3GeneralSafety
import P3GeneralTyped

namespace Production.Standard.General.Source
open PartC
set_option autoImplicit false
variable {α : Type}

-- Lists retain the partition into result packs. Static checks see all
-- retained children, even those that do not run. A #switch discards its
-- unselected children *before* this judgment.
mutual
inductive Typed : Node α → List Ground → Prop where
  | formed {site f children groups outputs} :
      Types children groups → f.signature groups outputs →
      Typed (.apply site f children) outputs
inductive Types : List (Node α) → List (List Ground) → Prop where
  | nil : Types [] []
  | cons {e es ys more} : Typed e ys → Types es more → Types (e::es) (ys::more)

end

-- A rule that changes only the set of accepted argument packs would
-- escape a value-only comparison.
theorem result {site : Occurrence} {f : Fragment α} {children outputs}
    (typed : Typed (.apply site f children) outputs)
    {compatible odin thor} (selected : Checked compatible odin thor (.apply site f children)) :
    ∃ g groups, (if native site compatible then odin site else thor site) = some g ∧
      Types children groups ∧ g.signature groups outputs := by
  cases typed with
  | formed more fits =>
    cases selected with
    | node nodeOK _ =>
      obtain ⟨_,g,picked,same⟩ := nodeOK
      exact ⟨g,_,picked,more,(same.1 _ _).mpr fits⟩

structure Rules (α : Type) where
  compatible : Bool
  odin : Occurrence → Option (Fragment α)
  thor : Occurrence → Option (Fragment α)

def Ready (rules : Rules α) (tree : Node α) (outputs : List Ground) :=
  Checked rules.compatible rules.odin rules.thor tree ∧ Typed tree outputs

def entry (program : Control.Project α) (tree : Node α) :=
  {program with entry := fun _ => some (evaluate tree)}

def selectedEntry (program : Control.Project α) (rules : Rules α) (tree : Node α) :=
  {program with entry := fun _ => expected rules.compatible rules.odin rules.thor tree}

theorem sameEntry {rules : Rules α} {tree results} (ready : Ready rules tree results)
    (program : Control.Project α) : selectedEntry program rules tree = entry program tree := by
  simp [selectedEntry,entry,composed ready.1]

-- Evaluation of the source program and its vet obligation use exactly
-- the same selected entry and actions. We compare all outcomes, including
-- divergent and faulting runs, without identifying a finite test with
-- the set of possible executions.
theorem command {rules : Rules α} {tree results} (ready : Ready rules tree results)
    (program : Control.Project α) (api : Public) (must : Context → Observation → Prop)
    (w : ThorShipReads.World) (effects : List Effect) :
    Flow.resolve w effects ((selectedEntry program rules tree).plan api must) =
      some (.valid (Flow.behavior (entry program tree).machine api must effects)) ∧
    (Flow.behavior (entry program tree).machine api must effects).memory =
      Flow.memory (selectedEntry program rules tree).machine := by
  rw [sameEntry ready]
  exact Control.Project.delivery _ _ _ _ _

-- An unsettled prerequisite is not an invalid program. Reject a
-- mandatory source error before entering any dependent host job.
inductive Preflight where
  | incomplete
  | invalid (primary : Cause) (related : List Cause)
  | ready

def prepare (facts : Preflight) (compile : Unit → Option Flow.Plan) : Option Flow.Plan :=
  match facts with
  | .incomplete => none
  | .invalid first rest => some (.reject first rest)
  | .ready => compile ()

theorem rejectEarly (first rest compile w) :
    assess w (prepare (.invalid first rest) compile) = .decided (.invalid first rest) := by
  exact decided.mpr ⟨_,rfl,rfl⟩

theorem unresolved (compile w) : assess w (prepare .incomplete compile) = .missing :=
  incomplete.mpr rfl

-- The input and policy are already selected. Host failure is final,
-- irrespective of the distinction between optional and required calls.
def schedule (p : Staging.Plan) (whereAt : Site) (job : Host.Process)
    (inactive keep : Flow.Plan) (continueWith : List Value → Shared → Flow.Plan) : Flow.Plan :=
  match p with
  | .omit => inactive
  | .retain => keep
  | .execute demand => .demand demand whereAt job continueWith
  | .reject => .reject ⟨"check","phase-run",whereAt,[]⟩ []

theorem noRuntimeRetry {job : Host.Process} {z mode} (stopped : Host.Process.result job = some z)
    (bad : Host.answer mode z.reason = none) (site skipped runtime k w es) :
    Flow.resolve w es (schedule (.execute mode) site job skipped runtime k) =
      some (Flow.badJob site z.reason) := by
  rw [schedule, Flow.resolve,stopped]
  simp [bad]

end Production.Standard.General.Source
