import P3PromotionCases
import P3PromotionProofs
import P3PlaceDelivery

namespace Production.Standard.Packages.Promoted
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial fromDiagnosis refused)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem success (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw out :=
  fromTrial delivered correct setup

theorem applied (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar edited) : Result t a ab ar edited out :=
  fromTrial afterEdit correct setup

theorem permRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar perm) : refused t a ab ar perm [permCause] :=
  fromDiagnosis correct permError setup

theorem clashRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar clash) : refused t a ab ar clash [clashCause] :=
  fromDiagnosis correct clashError setup

theorem conflictRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar conflict) : refused t a ab ar conflict [conflictCause] :=
  fromDiagnosis correct conflictError setup

theorem bothRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar both) : refused t a ab ar both [bothCause] :=
  fromDiagnosis correct bothError setup

theorem paramRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar param) : refused t a ab ar param [paramCause] :=
  fromDiagnosis correct paramError setup

theorem otherRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar other) : refused t a ab ar other [otherCause] :=
  fromDiagnosis correct otherError setup

theorem taggedRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar tagged) : refused t a ab ar tagged [taggedCause] :=
  fromDiagnosis correct taggedError setup

end Production.Standard.Packages.Promoted
