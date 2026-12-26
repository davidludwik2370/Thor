import P3ResultCases
import P3PlaceDelivery

namespace Production.Standard.Packages.Optional
open PartC Flow
open Reviewed.OrdinaryTests (Setup Result fromTrial fromBytes fromDiagnosis refused)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem success (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw out :=
  fromTrial delivered correct setup

theorem discardedRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar wrongBlank) : refused t a ab ar wrongBlank [unexpected] :=
  fromDiagnosis correct incorrect setup

theorem exitRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar wrongExit) : refused t a ab ar wrongExit [unavailable] :=
  fromDiagnosis correct noStatus setup

theorem hostRejected (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar failedJob) : refused t a ab ar failedJob [reached] := by
  have bad := Calibration.refused atUse
    (env := t.equipment) more (act := .vet) (by simp) setup.vet
  have seen : Calibration.loaded failedJob := by decide +kernel
  exact fromBytes correct setup seen bad

open RequestTests (host)
open Reviewed.Tests (ask)
open Calls.Tests (supports)

theorem trapBuild (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t failing .build) :
    ∃ y s image, Client.Exit t.processor a (ask failing .build) (.done y) s 0 ∧
      s.published = [image] ∧ Stops.Traps t a y image [] (site (95,111)) 0 failureMessage :=
  Stops.built runtimeTrap correct platform fair ready

theorem trapRun (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t failing .run) :
    ∃ y s child last, Client.Exit t.processor a (ask failing .run) (.done y) s 0 ∧
      s.children = [child] ∧ Stops.Traps t a y child.image [] (site (95,111)) 0 failureMessage ∧
      (∃ binary, t.processor.build a.platform Revision.sources Native.buildArgs = some binary ∧
        Native.Prefix t.processor (t.processor.start (Native.initial Revision.sources a
          (ask failing .run) binary)) (Native.empty (ask failing .run)) last s) ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o →
        (∃ code, t.processor.resume last child o code) ∧
        ∀ code, t.processor.resume last child o code → ∃ n, code = some n ∧ n ≠ 0 :=
  Stops.ran runtimeTrap correct platform fair ready

theorem trapVet (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t failing .vet) :
    ∃ y s report, Client.Exit t.processor a (ask failing .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode :=
  Stops.vetted runtimeTrap correct platform fair ready

end Production.Standard.Packages.Optional
