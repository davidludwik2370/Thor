import P3MapCases
import P3OrdinaryTests
import P3PrimaryFields

namespace Production.Standard.Packages.Parallel
open PartC Flow Reviewed
open RequestTests (host)
open Reviewed.Tests (prepared ask)
open Reviewed.OrdinaryTests (Setup both)
set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

variable {t : Tools} {a ab ar : Attempt} {text : String} {jobs : Nat} {g : Program}

theorem ordinary (proof : Primary.Tasks t) (ok : Setup t a ab ar text)
    (hit : ready text jobs = some g) : both t a ab ar text (meaning g) := by
  obtain ⟨loaded,_,_,fixed⟩ := selected hit
  have source := fun more => fixed (env := t.equipment) more (act := .vet) (by simp) ok.vet
  have initial := Calibration.entry (env := t.equipment) (act := .vet) loaded (by simp) ok.vet
  have build : Same t.equipment host (ask text .vet) (ask text .build)
      (prepared text .vet) (prepared text .build) :=
    ⟨initial,Calibration.entry loaded (by simp) ok.build,rfl,rfl⟩
  have run : Same t.equipment host (ask text .vet) (ask text .run)
      (prepared text .vet) (prepared text .run) :=
    ⟨initial,Calibration.entry loaded (by simp) ok.run,rfl,rfl⟩
  rw [← ok.vetHost] at build run source
  exact Primary.joint (a := a) (ab := ab) (ar := ar) (c := (prepared text .vet).command)
    (buildCmd := (prepared text .build).command) (runCmd := (prepared text .run).command)
    (Primary.fromTasks proof) source ok.vetFair (ok.buildHost.trans ok.vetHost.symm)
    (ok.runHost.trans ok.vetHost.symm) ok.buildFair ok.runFair build run
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

def observation (r : Answer) := Observation.finite r.output r.result r.shared

-- Both observations come from the same input and initial state. Neither
-- order of printing is compulsory. Every machine execution still has
-- to correspond to a permitted outcome of the same source.
theorem alternatives (proof : Primary.Tasks t) (ok : Setup t a ab ar order) :
    ∃ b, both t a ab ar order b ∧
      b.may (initial [] []) (observation firstRemote) ∧
      b.may (initial [] []) (observation firstCaller) ∧
      ¬b.must (initial [] []) (observation firstRemote) ∧
      ¬b.must (initial [] []) (observation firstCaller) := by
  have someGraph : (ready order 240).isSome := by decide +kernel
  obtain ⟨graph,hit⟩ := Option.isSome_iff_exists.mp someGraph
  have left := possible hit remotePath
  have right := possible hit callerPath
  refine ⟨_,ordinary proof ok hit,left,right,?_⟩
  have on := (selected hit).2.2.1
  unfold meaning runtime Program.prepared Calls.Mapping.runtime at left right ⊢
  simp only [on,ite_true] at left right ⊢
  have diff : observation firstRemote ≠ observation firstCaller := by
    intro e
    have diffOut : firstRemote.output ≠ firstCaller.output := by decide +kernel
    exact diffOut (Observation.finite.inj e).1
  obtain ⟨q,hq,h1⟩ := left
  obtain ⟨r,hr,h2⟩ := right
  exact ⟨fun must => diff (must.1 r hr _ h2).symm,fun must => diff (must.1 q hq _ h1)⟩

-- One feasible invalid prefix does exclude a safe verdict, regardless
-- of which orders or allocation failures a concrete run happens to see.
theorem noFalseSafe (proof : Primary.Tasks t) (platform : a.platform = host)
    (fair : Schedule.Fair a.choices) (support : Calls.Tests.supports t stale .vet) :
    ∃ y log n r, Client.Exit t.processor a (ask stale .vet) (.done y) log n ∧
      log.sourceWrites = [] ∧ log.reports = [r] ∧ r.verdict ≠ .safe := by
  have someGraph : (ready stale 240).isSome := by decide +kernel
  obtain ⟨graph,hit⟩ := Option.isSome_iff_exists.mp someGraph
  have fixed := fun more => (selected hit).2.2.2 (env := t.equipment) more (act := .vet) (by simp) support
  have req : Client.Request (ask stale .vet) (prepared stale .vet).command .vet := ⟨rfl,rfl,rfl⟩
  rw [← platform] at fixed
  have duty := proof.vet a _ _ _ _ fair fixed req
  obtain ⟨y,_,log,n,_,_,_,exit,_,_,_,_,r,shown,sound,_⟩ := Primary.vet duty req
  refine ⟨y,log,n,r,exit,duty.2 _ _ _ exit,shown,?_⟩
  intro safe
  rw [Vetting.Sound,safe] at sound
  exact Vetting.incompatible sound.2.2.2 (fault hit staleRead)

end Production.Standard.Packages.Parallel
