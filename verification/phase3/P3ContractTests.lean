import P3ContractProofs
import P3CalibrationCases
import P3PackageCases

namespace Production.Standard.Packages.ContractExample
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

def raw := include_str "fixtures/contracts/main.thor"
def out := [Blocks.newline 42]

theorem ok : trial raw 120 500 = some out := by decide +kernel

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


-- A promise can fail separately in the callee and at a caller relying
-- on that promise. Only the use after transfer has a related move site.
def active := substitute raw ".write(xs)" ".read(xs)"
def site : Cause := ⟨"check","contract-read",("/p/main.thor",127,136),
  [("/p/main.thor",165,175)]⟩
theorem invalid : refusal active 120 = some site := by decide +kernel

def stale := substitute raw "release(moved)" "release(moved)\n    fmt.println(part[0])"
def useSite : Cause := ⟨"check","contract-check",("/p/main.thor",644,648),
  [("/p/main.thor",596,608)]⟩
theorem retired : refusal stale 120 = some useSite := by decide +kernel

theorem blocked {act} (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : supports t active act) :
    ∃ ds : List Notice, ∃ log n, ds.map cause = [site] ∧ OriginalReport (ask active act) ds ∧
      Client.Exit t.processor a (ask active act) (.refused ds) log n ∧ Client.Refused log n :=
  Calibration.blocked invalid correct platform fair member ready

theorem callerBlocked {act} (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : supports t stale act) :
    ∃ ds : List Notice, ∃ log n, ds.map cause = [useSite] ∧ OriginalReport (ask stale act) ds ∧
      Client.Exit t.processor a (ask stale act) (.refused ds) log n ∧ Client.Refused log n :=
  Calibration.blocked retired correct platform fair member ready

end Production.Standard.Packages.ContractExample
