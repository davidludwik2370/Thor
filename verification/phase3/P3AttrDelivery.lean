import P3AttrCases
import P3PlaceDelivery

namespace Production.Standard.Packages.Tagged
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial fromDiagnosis refused)
set_option autoImplicit false

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem success (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw out :=
  fromTrial delivered correct setup

theorem unusedRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar used) : refused t a ab ar used [reference] :=
  fromDiagnosis correct dormant setup

theorem allocatedRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar active) : refused t a ab ar active [path] :=
  fromDiagnosis correct reached setup

theorem suppressionRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar invalid) : refused t a ab ar invalid [label] :=
  fromDiagnosis correct badRule setup

end Production.Standard.Packages.Tagged
