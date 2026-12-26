import P3DependentCases
import P3PlaceDelivery

namespace Production.Standard.Packages.Dependent
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial refused)
set_option autoImplicit false

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem success (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw out :=
  fromTrial delivered correct setup

theorem inconsistent (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar wrong) : refused t a ab ar wrong [errorAt 531] :=
  ⟨Calibration.denied denied correct setup.vetHost setup.vetFair (by simp) setup.vet,
   Calibration.denied denied correct setup.buildHost setup.buildFair (by simp) setup.build,
   Calibration.denied denied correct setup.runHost setup.runFair (by simp) setup.run⟩

end Production.Standard.Packages.Dependent
