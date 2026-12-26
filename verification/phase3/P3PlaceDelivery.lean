import P3PlaceInteractions
import P3OrdinaryTests

namespace Production.Standard.Reviewed.OrdinaryTests
open PartC Flow
open RequestTests (host)
open Packages.Calibration (trial)
open Packages.Places (raw out contracted staged swap conflict frozen)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

variable {t : Tools} {more : Source} {a ab ar : Attempt} {text : String}
variable {jobs steps : Nat} {effects : List Effect}

-- Transport one independent run to a single meaning for the three
-- requests. No assumption about what the compiler accepted, what it
-- generated or which verdict the analyzer returned.
def Result (t : Tools) (a ab ar : Attempt) (text : String) (effects : List Effect) : Prop :=
  ∃ b, both t a ab ar text b ∧ Vetting.Safe b.memory ∧
    ∀ args stdin, Returns b args stdin effects [] (Blocks.Tests.initialHeap stdin).shared

private theorem loaded {g} (seen : Packages.Calibration.visit text = some g) :
    Packages.Calibration.loaded text := by
  unfold Packages.Calibration.visit at seen
  dsimp only at seen
  split at seen <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true] at ok
  exact ok.1.1

theorem fromTrial (hit : trial text jobs steps = some effects)
    (correct : Correct (standard t.equipment more) t) (setup : Setup t a ab ar text) :
    Result t a ab ar text effects := by
  obtain ⟨graph,e⟩ := Packages.Calibration.full hit
  obtain ⟨_,seen,_⟩ := Option.bind_eq_some_iff.mp hit
  have chosen := e.verdict (env := t.equipment) more (act := .vet) (by simp) setup.vet
  exact ⟨_,fromBytes correct setup (loaded seen) chosen,e.safe,fun args stdin =>
    checked (r := graph.runtime) (fun _ _ => rfl) (e.begins args stdin) (e.terminates stdin) []⟩

theorem orderedWrites (correct : Correct (standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw out :=
  fromTrial Packages.Places.ok correct setup

theorem dualStage (correct : Correct (standard t.equipment more) t)
    (setup : Setup t a ab ar staged) : Result t a ab ar staged (Packages.Places.output [32,54]) :=
  fromTrial Packages.Places.twoStages correct setup

theorem contractWrites (correct : Correct (standard t.equipment more) t)
    (setup : Setup t a ab ar contracted) : Result t a ab ar contracted (Packages.Places.output [42]) :=
  fromTrial Packages.Places.twoWrites correct setup

theorem borrowedSwap (correct : Correct (standard t.equipment more) t)
    (setup : Setup t a ab ar swap) : refused t a ab ar swap [conflict 135 146] := by
  have denied := Packages.Calibration.refused Packages.Places.scopedConflict
    (env := t.equipment) more (act := .vet) (by simp) setup.vet
  have seen : Packages.Calibration.loaded swap := by decide +kernel
  exact fromBytes correct setup seen denied

theorem fixedFields (correct : Correct (standard t.equipment more) t)
    (setup : Setup t a ab ar Packages.Places.fixed) :
    refused t a ab ar Packages.Places.fixed
      [frozen 435 448, frozen 450 464, frozen 466 473] := by
  obtain ⟨g,hit,errors⟩ := Option.map_eq_some_iff.mp Packages.Places.violations
  have denied := Packages.Calibration.first (env := t.equipment) more (act := .vet)
    (by simp) setup.vet hit
  simp only [Packages.Program.plan,errors,resolve,Option.map] at denied
  exact fromBytes correct setup (loaded hit) denied

theorem fromDiagnosis (correct : Correct (standard t.equipment more) t)
    {s : String} {c : Cause} (bad : Packages.Calibration.diagnoses s = some [c])
    (setup : Setup t a ab ar s) : refused t a ab ar s [c] :=
  ⟨Packages.Calibration.denied bad correct setup.vetHost setup.vetFair (by simp) setup.vet,
   Packages.Calibration.denied bad correct setup.buildHost setup.buildFair (by simp) setup.build,
   Packages.Calibration.denied bad correct setup.runHost setup.runFair (by simp) setup.run⟩

end Production.Standard.Reviewed.OrdinaryTests
