import P3ConstantCases
import P3PlaceDelivery

namespace Production.Standard.Packages.Sequences
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial fromBytes refused)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 95000000

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem delivered (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw output :=
  fromTrial ok correct setup

theorem denied {s c rest}
    (errors : causes s = some (c::rest))
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar s) : refused t a ab ar s (c::rest) := by
  obtain ⟨g,hit,issues⟩ := Option.map_eq_some_iff.mp errors
  have rejected := Calibration.first (env := t.equipment) more (act := .vet)
    (by simp) setup.vet hit
  simp only [Program.plan,issues,resolve,Option.map] at rejected
  have seen : Calibration.loaded s := by
    unfold Calibration.visit at hit
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i yes
    simp only [Bool.and_eq_true] at yes
    exact yes.1.1
  exact fromBytes correct setup seen rejected

theorem countDenied (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar negative) :
    refused t a ab ar negative [issue "expr-repeat" 64 73] := denied sign correct setup

theorem kindDenied (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar mixed) :
    refused t a ab ar mixed [issue "expr-concat" 71 79] := denied kind correct setup

end Production.Standard.Packages.Sequences
