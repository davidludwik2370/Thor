import P3DefaultCases
import P3PlaceDelivery

namespace Production.Standard.Packages.Defaults
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial refused)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 65000000

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem selected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw out :=
  fromTrial choose correct setup

theorem supplied (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar overrideOnly) :
    Result t a ab ar overrideOnly [Blocks.newline 11] :=
  fromTrial skip correct setup

theorem captured (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar capture) : refused t a ab ar capture [issue] :=
  ⟨Calibration.denied blocked correct setup.vetHost setup.vetFair (by simp) setup.vet,
   Calibration.denied blocked correct setup.buildHost setup.buildFair (by simp) setup.build,
   Calibration.denied blocked correct setup.runHost setup.runFair (by simp) setup.run⟩

end Production.Standard.Packages.Defaults
