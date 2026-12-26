import P3CompanionCases
import P3CompanionProofs

namespace Production.Standard.Packages.Companion.Tests
open PartC Flow
open RequestTests (host)
open Blocks.Tests (initialHeap)
set_option autoImplicit false

variable {t : Tools} {more : Source} {a : Attempt}
variable (correct : Correct (Reviewed.standard t.equipment more) t)
variable (platform : a.platform = host) (fair : Schedule.Fair a.choices)
include correct platform fair

theorem built (ready : t.equipment host (Production.Scope.profile host (Replay.input mixed .build).command))
    (args stdin) :
    ∃ y s image, Client.Exit t.processor a (Replay.ask mixed .build) (.done y) s 0 ∧
      s.published = [image] ∧ ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite [Blocks.newline 42] (.returned []) (initialHeap stdin).shared :=
  Replay.built pass correct platform fair ready args stdin

theorem ran (ready : t.equipment host (Production.Scope.profile host (Replay.input mixed .run).command)) :
    ∃ y s child, Client.Exit t.processor a (Replay.ask mixed .run) (.done y) s 0 ∧
      s.children = [child] ∧ ∀ o, t.processor.execute a.platform child.image (initial [] []) o ↔
        o = .finite [Blocks.newline 42] (.returned []) Literal.initial :=
  Replay.ran pass correct platform fair ready

theorem vetted (ready : t.equipment host (Production.Scope.profile host (Replay.input mixed .vet).command)) :
    ∃ y s report, Client.Exit t.processor a (Replay.ask mixed .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode :=
  Replay.vetted pass correct platform fair ready

theorem blocked {act} (member : act ∈ Replay.modes)
    (ready : t.equipment host (Production.Scope.profile host (Replay.input invalid act).command)) :
    Reviewed.Denial t a (Replay.ask invalid act) [cause 70 72] :=
  Replay.blocked reject correct platform fair member ready

end Production.Standard.Packages.Companion.Tests
