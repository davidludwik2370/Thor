import P3QueryCases
import P3PlaceDelivery

namespace Production.Standard.Packages.Query.Tests
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial fromBytes refused)
set_option autoImplicit false

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem delivered (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw out :=
  fromTrial printed correct setup

theorem rejected {text reason} (err : issue text = some reason)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar text) : refused t a ab ar text [reason] := by
  have loaded : Calibration.loaded text := by
    unfold issue at err
    dsimp only at err
    split at err <;> try contradiction
    rename_i ok
    simp only [Bool.and_eq_true] at ok
    exact ok.1.1.1
  exact fromBytes correct setup loaded
    (diagnosed (env := t.equipment) err more (act := .vet) (by simp) setup.vet)

theorem mixedRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar mixed) : refused t a ab ar mixed [bad 107 112] :=
  rejected wrongType correct setup

theorem emptyRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar noResult) : refused t a ab ar noResult [bad 72 96] :=
  rejected empty correct setup

end Production.Standard.Packages.Query.Tests
