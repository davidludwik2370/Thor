import P3Stops
import P3PlaceProofs
import P3PackageCases

namespace Production.Standard.Packages.Places
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (ask)
open Calls.Tests (supports)
open Blocks.Tests (initialHeap)
open Calibration (trial refusal visit)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 95000000

open Tests (substitute)

def raw := include_str "fixtures/places/main.thor"
def output (xs : List Int) := xs.map (fun i => Blocks.newline (BitVec.ofInt 64 i))
def out := output [-2,0,2,6,7,5,7,5,3,1,2,1,32]
theorem ok : trial raw 100 600 = some out := by decide +kernel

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

-- The first address is captured. The second address fails before
-- the third address, any RHS, a store or an unwind can occur.
def off := substitute raw "view[mark(0)]" "view[mark(2)]"
def blame : Site := ("/p/main.thor",286,299)
theorem bounds : Stops.trap off 100 600 = some (output [-2,2],blame,1) := by decide +kernel

theorem trapBuild (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t off .build) :
    ∃ y s image, Client.Exit t.processor a (ask off .build) (.done y) s 0 ∧
      s.published = [image] ∧ Stops.Bounds t a y image (output [-2,2]) blame 1 :=
  Stops.built bounds correct platform fair ready

theorem trapRun (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t off .run) :
    ∃ y s child last, Client.Exit t.processor a (ask off .run) (.done y) s 0 ∧
      s.children = [child] ∧ Stops.Bounds t a y child.image (output [-2,2]) blame 1 ∧
      (∃ binary, t.processor.build a.platform Revision.sources Native.buildArgs = some binary ∧
        Native.Prefix t.processor (t.processor.start (Native.initial Revision.sources a
          (ask off .run) binary)) (Native.empty (ask off .run)) last s) ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o →
        (∃ code, t.processor.resume last child o code) ∧
        ∀ code, t.processor.resume last child o code → ∃ n, code = some n ∧ n ≠ 0 :=
  Stops.ran bounds correct platform fair ready

theorem trapVet (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t off .vet) :
    ∃ y s report, Client.Exit t.processor a (ask off .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode :=
  Stops.vetted bounds correct platform fair ready

def fixed := substitute raw "box :=" "box :>"
def frozen (i j : Nat) : Cause :=
  ⟨"check","binding-immutable",("/p/main.thor",i,j),[("/p/main.thor",405,408)]⟩

theorem violations : Calibration.diagnoses fixed =
    some [frozen 435 448, frozen 450 464, frozen 466 473] := by decide +kernel

theorem blocked {act} (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : supports t fixed act) :
    Reviewed.Denial t a (ask fixed act) [frozen 435 448, frozen 450 464, frozen 466 473] :=
  Calibration.denied violations correct platform fair member ready

end Production.Standard.Packages.Places
