import P3IterationBoundary
import P3PlaceDelivery

namespace Production.Standard.Packages.Trips
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial fromDiagnosis refused)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem success (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw out :=
  fromTrial delivered correct setup

theorem rangeRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar rangeBad) : refused t a ab ar rangeBad [native] :=
  fromDiagnosis correct byRange setup

theorem indexRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar indexBad) : refused t a ab ar indexBad [fixed] :=
  fromDiagnosis correct readOnly setup

theorem exitsSwitch (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar (switching "break")) :
    Result t a ab ar (switching "break") (output [1,11,12,3,13]) :=
  fromTrial breaksSwitch correct setup

theorem leaves (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar (over "break")) : Result t a ab ar (over "break") (output [127]) :=
  fromTrial breakEarly correct setup

open RequestTests (host)
open Reviewed.Tests (ask)
open Calls.Tests (supports)

theorem trapBuild (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t (over "continue") .build) :
    ∃ y s image, Client.Exit t.processor a (ask (over "continue") .build) (.done y) s 0 ∧
      s.published = [image] ∧ Stops.Traps t a y image (output [127]) (site (82,84)) 1 Calls.Iteration.overflow :=
  Stops.built oneTooMany correct platform fair ready

theorem trapRun (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t (over "continue") .run) :
    ∃ y s child last, Client.Exit t.processor a (ask (over "continue") .run) (.done y) s 0 ∧
      s.children = [child] ∧ Stops.Traps t a y child.image (output [127]) (site (82,84)) 1 Calls.Iteration.overflow ∧
      (∃ binary, t.processor.build a.platform Revision.sources Native.buildArgs = some binary ∧
        Native.Prefix t.processor (t.processor.start (Native.initial Revision.sources a
          (ask (over "continue") .run) binary)) (Native.empty (ask (over "continue") .run)) last s) ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o →
        (∃ code, t.processor.resume last child o code) ∧
        ∀ code, t.processor.resume last child o code → ∃ n, code = some n ∧ n ≠ 0 :=
  Stops.ran oneTooMany correct platform fair ready

theorem trapVet (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t (over "continue") .vet) :
    ∃ y s report, Client.Exit t.processor a (ask (over "continue") .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode :=
  Stops.vetted oneTooMany correct platform fair ready

end Production.Standard.Packages.Trips
