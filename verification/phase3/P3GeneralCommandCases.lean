import P3GeneralCommandLink
import P3GeneralCallableCases
import P3GeneralPublicationCases
import P3GeneralSafetyCases
import P3HostBridgeTests

namespace Production.Standard.General.Source.Sequence.Tests
open PartC Control Control.Cases
open Flow.Bridge.Tests (on onResult)
open Host.Tests (recurse running x y)
open Staging.Publication.Tests (image copies host restored empty result restoredTree)
set_option autoImplicit false

-- An already resolved fragment, with a concrete table and executable
-- entry for every context. The selector and evaluator agree on its body.
def fragment (body : Code) : Fragment W :=
  ⟨fun groups outputs => groups = [] ∧ outputs = [],fun _ => body⟩

def rt (body : Code) : Runtime W where
  rules := ⟨false,fun _ => some (fragment body),fun _ => none⟩
  domain _ := True
  bodies _ := some (.apply Safety.Cases.inherited (fragment body) [])
  ready := by
    refine ⟨fun _ => by simp,?_⟩
    intro c tree get
    cases get
    exact ⟨[],.node ⟨rfl,fragment body,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
      (by simp),.formed .nil ⟨rfl,rfl⟩⟩
  project := Control.Cases.project false body
  api := ⟨[],[],[],[]⟩
  must _ _ := False

theorem bodyChosen (body : Code) : evaluated (rt body) = Control.Cases.project false body := by
  simp [evaluated,evaluateAll,rt,evaluate,fragment,Control.Cases.project]

theorem projected (body : Code) (es : List Effect) :
    (semantics (rt body) es).memory = Flow.memory (Control.Cases.project false body).machine := by
  rw [semantics,bodyChosen]
  rfl

def profile : Config := ⟨.normal,false⟩
def request (job : Host.Process) : Job :=
  ⟨true,.explicitValue,⟨true,true,true,true,1,true,true,[]⟩,site 5,job⟩
def declined : Steps W := .invalid ⟨"check","test",site 8,[]⟩ []
def good : Steps W := .done (rt main)
def different : Steps W := .done (rt paths)

def jobs : Steps W :=
  .stage (request (on (some (Blocks.newline 1)) x Literal.initial)) declined declined fun vs state =>
    if vs = [x] ∧ state = Literal.initial then
      .stage (request (on (some (Blocks.newline 2)) y host.shared)) declined declined fun us after =>
        if us = [y] ∧ after = host.shared then different else declined
    else declined

theorem inOrder (before : List Effect) :
    finish profile jobs before = .ready (rt paths) (before ++ trace [1,2]) := by
  simp [jobs,policy,profile,Staging.schedule,trace,different,finish,request,onResult,Host.answer]

theorem commonTrace (w before) :
    Flow.resolve w before (plan profile jobs) =
      some (.valid (semantics (rt paths) (before ++ trace [1,2]))) ∧
    ok paths [] ∧ Vetting.Failure (semantics (rt paths) (before ++ trace [1,2])).memory [site 77] :=
  ⟨by rw [agrees,inOrder]; rfl,alternatives.1,by rw [projected]; exact otherPath⟩

theorem noFalseSafe {report : Native.Report} (claims : report.verdict = .safe) (code : Int)
    (w : ThorShipReads.World) (es : List Effect) :
    ¬Vetting.Sound (semantics (rt paths) (es ++ trace [1,2])).memory report code := by
  have reach : Vetting.Failure (Flow.memory (selected (rt paths)).machine) [site 77] := by
    unfold selected
    rw [agreeAll (rt paths).ready]
    apply (congrArg (fun p => Vetting.Failure (Flow.memory (Control.Project.machine p)) [site 77]) (bodyChosen paths)).mpr
    exact otherPath
  exact fromTrace (commonTrace w es).1 (inOrder es) reach claims code

theorem reconstructed (keep off : Steps W) (next es) :
    finish profile (.stage (request (on none image.value host.shared)) off keep next) es =
      finish profile (next [image.value] host.shared) es := by
  have ran := onResult none image.value host.shared
  have exec : policy profile (request (on none image.value host.shared)) = .execute .value := rfl
  simpa using (Sequence.value exec ran restoredTree off keep next es).1

def waiting := request recurse.process

theorem neverReturns (w) :
    Flow.Infinite w (plan profile (.stage waiting declined good (fun _ _ => good))) := by
  rw [divergent (es := []),finish,show policy profile waiting = .execute .value from rfl]
  have none : Host.Process.result waiting.process = Option.none := (Host.diverges recurse).mpr running
  simp only [none]

theorem skipped (w es) :
    Flow.resolve w es (plan profile (.stage {waiting with active := false} good declined
      (fun _ _ => different))) = some (.valid (semantics (rt main) es)) ∧
    Vetting.Safe (semantics (rt main) es).memory :=
  ⟨by rw [agrees]; rfl, by rw [projected]; exact allInputs false⟩

theorem debugRetains (w es) :
    Flow.resolve w es (plan ⟨.normal,true⟩ (.stage {waiting with need := .optional} declined good
      (fun _ _ => different))) = some (.valid (semantics (rt main) es)) := by
  rw [agrees]
  rfl

def two : Host.Process :=
  ⟨Unit,(),fun _ _ => .halt (.returned [x,y]) Literal.initial⟩

theorem noRetry (w es) :
    Flow.resolve w es (plan profile (.stage {request two with need := .optional} good good
      (fun _ _ => good))) = some (Flow.badJob (site 5) (.returned [x,y])) := by
  have ended : two.result = some ⟨[],.returned [x,y],Literal.initial⟩ :=
    Host.Process.finished.mpr ⟨1,rfl⟩
  exact noRuntimeRetry (mode := .value) ended rfl _ _ _ _ _ _

noncomputable def hidden : Job :=
  {waiting with
    facts := Application.Callable.work (Functions.graph (Functions.Cases.exampleProgram true)) Functions.Cases.caller ⟨true,true,true,true⟩}

theorem rejected (debug es) :
    finish ⟨.override,debug⟩ (.stage hidden good good (fun _ _ => good)) es =
      .error ⟨"check","phase-run",site 5,[]⟩ [] := by
  exact mandatory (j := hidden) rfl (by decide) (Application.Callable.Examples.nestedEffect debug) _ _ _ _

end Production.Standard.General.Source.Sequence.Tests
