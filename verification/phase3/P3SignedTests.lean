import P3Stops
import P3PackageCases

namespace Production.Standard.Packages.Signed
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

def raw := include_str "fixtures/subscripts/main.thor"
def output (xs : List Int) := xs.map (fun i => Blocks.newline (BitVec.ofInt 64 i))
def out := output [1,-1,-2,6,3,6,23]
def limits (x : String) := substitute raw "mark(1):mark(-1)" x
def equalEnds := substitute (limits "mark(4):mark(4)") "    middle[mark(-2)] = mark(6)\n" ""

theorem ok : trial raw 60 450 = some out := by decide +kernel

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

-- A reversed interval still evaluates both endpoints in order. The
-- one live owner belongs to the scope that the trap never unwinds.
def reversed := limits "mark(4):mark(2)"
def blame : Site := ("/p/main.thor",338,358)
theorem bounds : Stops.trap reversed 60 450 = some (output [4,2],blame,1) := by decide +kernel

theorem trapBuild (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t reversed .build) :
    ∃ y s image, Client.Exit t.processor a (ask reversed .build) (.done y) s 0 ∧
      s.published = [image] ∧ Stops.Bounds t a y image (output [4,2]) blame 1 :=
  Stops.built bounds correct platform fair ready

theorem trapRun (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t reversed .run) :
    ∃ y s child last, Client.Exit t.processor a (ask reversed .run) (.done y) s 0 ∧
      s.children = [child] ∧ Stops.Bounds t a y child.image (output [4,2]) blame 1 ∧
      (∃ binary, t.processor.build a.platform Revision.sources Native.buildArgs = some binary ∧
        Native.Prefix t.processor (t.processor.start (Native.initial Revision.sources a
          (ask reversed .run) binary)) (Native.empty (ask reversed .run)) last s) ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o →
        (∃ code, t.processor.resume last child o code) ∧
        ∀ code, t.processor.resume last child o code → ∃ n, code = some n ∧ n ≠ 0 :=
  Stops.ran bounds correct platform fair ready

theorem trapVet (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t reversed .vet) :
    ∃ y s report, Client.Exit t.processor a (ask reversed .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode :=
  Stops.vetted bounds correct platform fair ready

end Production.Standard.Packages.Signed
