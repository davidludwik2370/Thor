import P3GeneralRequestPlan
import P3GeneralCallPolicyCases
import P3GeneralMixedRuleCases
import P3GeneralCommandCases
import P3GeneralReferenceCases

namespace Production.Standard.General.Requests.Plan.Tests
open PartC Source Sequence Source.Cases Control.Cases
open Flow.Bridge.Tests (on onResult)
open Host.Tests (x recurse running)
open Source.Sequence.Tests (declined request waiting)
open Source.Mixed.Tests (pieces retained)
open Production.Standard.General.Reference.Tests (app)
open Requests.Tests (build vet)
set_option autoImplicit false

theorem prepared {files}
    (parent : FileRules.atSite files form.atSource = some .thor)
    (child : FileRules.atSite files (literal 4).atSource = some .thor) :
    Prepared (Mixed.dictionary files build (pieces true))
      (fun _ => True) (fun _ => some body) :=
  entries (forms := fun _ => some Wiring.Tests.selection) (fun _ => iff_of_true trivial rfl)
    (fun _ => .some (retained parent child))

-- Only the exact returned value and heap lead to the selected package.
def staged : Sequence.Steps W :=
  .stage (request (on (some (Blocks.newline 1)) x Literal.initial)) declined declined fun vs state =>
    if vs = [x] ∧ state = Literal.initial then .done (runtime app) else declined

def inputs (a : Preflight) : Prepare W := fun _ _ => ⟨a,fun _ => some staged⟩

theorem throughJob :
    finish (Fold.profile (Requests.project build)) staged [] =
      .ready (runtime app) (trace [1]) := by
  have mode : Fold.profile (Requests.project build) = ⟨.required,true⟩ := rfl
  rw [mode]
  simp [staged,policy,Staging.schedule,trace,finish,request,onResult,Host.answer]

theorem sameProgram (p req) (i : Origins.Prepared) :
    reading (uniform (reader (inputs .ready))) p req {i with command := vet} =
      .decided (.valid (app.semantics (trace [1]))) := by
  apply (Plan.decision (Requests.Tests.agree i).2 _).mpr
  exact .inl ⟨rfl,staged,rfl,by rw [throughJob,Sequence.decision,(installed app _).2]⟩

theorem original (p req) (i : Origins.Prepared) (why : Cause) :
    reading (uniform (reader (inputs (.invalid why [])))) p req {i with command := vet} =
      .decided (.invalid why []) := by
  apply (Plan.decision (Requests.Tests.agree i).2 _).mpr
  exact .inr ⟨why,[],rfl,rfl⟩

theorem absent (p req) (i : Origins.Prepared) :
    reading (uniform (reader (inputs .incomplete))) p req {i with command := vet} =
      .missing := rfl

-- A missing member check cannot manufacture an error (or success) for
-- one command while another uses the very same source plan.
noncomputable def uncertain (a : Preflight) : Prepare W := fun _ _ =>
  ⟨a,fun _ => Static.compile {Static.Tests.input [] with candidates := none}
    true declined declined Static.Tests.later⟩

theorem unanswered (p req) (i : Origins.Prepared) (why : Cause) :
    let read := fun a cmd =>
      reading (uniform (reader (uncertain a))) p req {i with command := cmd}
    read .ready build = .missing ∧
    read .ready Requests.Tests.run = .missing ∧
    read .ready vet = .missing ∧
    read (.invalid why []) vet = .decided (.invalid why []) := by
  dsimp only
  refine ⟨incomplete (Requests.Tests.agree i).1 rfl rfl rfl,?_,
    incomplete (Requests.Tests.agree i).2 rfl rfl rfl,?_⟩
  · rfl
  · apply (Plan.decision (Requests.Tests.agree i).2 _).mpr
    exact .inr ⟨why,[],rfl,rfl⟩

-- A nonterminating job matters in normal mode, but this optional call
-- must stay at runtime for a required-only command.
def optional : Sequence.Steps W :=
  .stage {waiting with need := .optional} declined (.done (runtime app)) (fun _ _ => declined)

theorem profile (es) :
    finish (Fold.profile (Requests.project {vet with flags := []})) optional es =
      .ready (runtime app) es ∧
    finish (Fold.profile (Requests.project {build with options := []})) optional es =
      .ready (runtime app) es ∧
    finish (Fold.profile (Requests.project {build with options := [], flags := []})) optional es =
      .diverges := by
  have none : Host.Process.result waiting.process = Option.none := (Host.diverges recurse).mpr running
  have normal : Fold.profile (Requests.project {build with options := [], flags := []}) =
      ⟨.normal,false⟩ := rfl
  unfold optional
  rw [normal]
  refine ⟨?_,?_,?_⟩
  · rw [finish]; rfl
  · rw [finish]; rfl
  rw [finish, show policy ⟨.normal,false⟩ {waiting with need := .optional} = .execute .value from rfl]
  simp only [none]

end Production.Standard.General.Requests.Plan.Tests

