import P3ScopeProofs
import P3CalibrationCases
import P3PackageCases

namespace Production.Standard.Packages.Renew
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (ask)
open Calls.Tests (supports)
open Blocks.Tests (initialHeap)
open Calibration (trial refusal visit)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

open Tests (substitute)

def raw := include_str "fixtures/renew/main.thor"
def out := [Blocks.newline 0,Blocks.newline 3,Blocks.newline 6]

theorem ok : trial raw 40 500 = some out := by decide +kernel

variable {t : Tools} {more : Source} {a : Attempt}

theorem built (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .build) (args stdin) :
    ∃ y s image, Client.Exit t.processor a (ask raw .build) (.done y) s 0 ∧ s.published = [image] ∧
      ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite out (.returned []) (initialHeap stdin).shared :=
  Calibration.built ok correct platform fair ready args stdin

theorem ran (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .run) :
    ∃ y s child, Client.Exit t.processor a (ask raw .run) (.done y) s 0 ∧ s.children = [child] ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o ↔
        o = .finite out (.returned []) Literal.initial :=
  Calibration.ran ok correct platform fair ready

theorem vetted (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t raw .vet) :
    ∃ y s report, Client.Exit t.processor a (ask raw .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode :=
  Calibration.vetted ok correct platform fair ready

end Production.Standard.Packages.Renew
