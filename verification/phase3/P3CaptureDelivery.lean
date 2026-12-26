import P3CaptureCases
import P3PlaceDelivery

namespace Production.Standard.Packages.Metadata
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial fromDiagnosis refused)
set_option autoImplicit false

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem success (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw out :=
  fromTrial delivered correct setup

theorem extraRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar extra) : refused t a ab ar extra [cause 721 731] :=
  fromDiagnosis correct blocked setup

theorem wrongRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar wrong) : refused t a ab ar wrong [cause 686 693] :=
  fromDiagnosis correct retargeted setup

end Production.Standard.Packages.Metadata
