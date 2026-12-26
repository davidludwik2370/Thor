import P3CalibrationCases
import P3PackageCases

namespace Production.Standard.Packages.Selected
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (ask)
open Calls.Tests (supports)
open Blocks.Tests (initialHeap)
open Calibration (trial refusal visit)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def raw := include_str "fixtures/choice/main.thor"
def out := [Blocks.newline 13,Blocks.newline 15]

theorem ok : trial raw 120 190 = some out := by decide +kernel
example : (visit raw).map (fun p => p.code.map Prod.fst) =
    some ["bump","main"] := by decide +kernel
example : (visit raw).map (fun p => Stage.locations p.code) =
    some [("main","/p/main.thor",391,404)] := by decide +kernel

-- Changing one threshold selects another arm. The inactive read now has an
-- obligation at its own original source bytes, independently of the
-- position of the selector and of the declaration of the binding.
def active := Tests.substitute raw "case < 5:" "case < 21:"
def site : Cause := ⟨"comptime","runtime-input",("/p/main.thor",580,585),[]⟩
theorem invalid : refusal active 120 = some site := by decide +kernel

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

theorem blocked {act} (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : supports t active act) :
    ∃ ds : List Notice, ∃ log n, ds.map cause = [site] ∧ OriginalReport (ask active act) ds ∧
      Client.Exit t.processor a (ask active act) (.refused ds) log n ∧ Client.Refused log n :=
  Calibration.blocked invalid correct platform fair member ready

end Production.Standard.Packages.Selected
