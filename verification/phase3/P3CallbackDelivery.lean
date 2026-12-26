import P3CallbackCases
import P3CallbackProofs
import P3PlaceDelivery

namespace Production.Standard.Packages.Callbacks
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial fromBytes refused)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000

-- No production output or decision is assumed for a specific input.
-- One conditional correctness hypothesis applies to all of them.
variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem delivered (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw out :=
  fromTrial execution correct setup

theorem owned (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar heap) : Result t a ab ar heap [Blocks.newline 42] :=
  fromTrial transfer correct setup

theorem guarded (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar action) : Result t a ab ar action [Blocks.newline 7] :=
  fromTrial void correct setup

theorem denied (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar bad) :
    refused t a ab ar bad [issue 230 238] := by
  obtain ⟨g,hit,errors⟩ := Option.map_eq_some_iff.mp blocked
  have rejected := Calibration.first (env := t.equipment) more (act := .vet)
    (by simp) setup.vet hit
  simp only [Program.plan,errors,resolve,Option.map] at rejected
  have seen : Calibration.loaded bad := by decide +kernel
  exact fromBytes correct setup seen rejected

end Production.Standard.Packages.Callbacks
