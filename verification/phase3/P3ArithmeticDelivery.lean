import P3ArithmeticCases
import P3PlaceDelivery

namespace Production.Standard.Packages.Operations
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial fromBytes refused)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 95000000

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem delivered (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw output :=
  fromTrial ok correct setup

theorem denied (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar wrong) :
    refused t a ab ar wrong [issue] := by
  have bad : Calibration.diagnoses wrong = some [issue] := mismatch
  obtain ⟨g,hit,errors⟩ := Option.map_eq_some_iff.mp bad
  have rejected := Calibration.first (env := t.equipment) more (act := .vet)
    (by simp) setup.vet hit
  simp only [Program.plan,errors,resolve,Option.map] at rejected
  have seen : Calibration.loaded wrong := by decide +kernel
  exact fromBytes correct setup seen rejected

end Production.Standard.Packages.Operations
