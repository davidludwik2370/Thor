import P3MigrationTests

namespace Production.Standard.Packages.Migration
open PartC Flow
open RequestTests (host)
open Tests (substitute)
open Reviewed.Tests (ask)
open Calls.Tests (supports prints)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

-- A token-only comparison loses this distinction. Moving the marker
-- across a newline or past another comment makes it ordinary trivia.
def suffix (after : String) := substitute helper "package main" ("package main" ++ after)

example : stopping plain (suffix "/*odin-bounds*/") = some (("/p/helper.thor",72,77),1) :=
  by decide +kernel
example : stopping caller (suffix "\t/*odin-bounds*/") = some (("/p/helper.thor",73,78),1) :=
  by decide +kernel
example : result plain (suffix "\n/*odin-bounds*/") = prints 42 := by decide +kernel
example : result plain (suffix " /*other*/ /*odin-bounds*/") = prints 42 := by decide +kernel
example : result plain (suffix " /*odin-bounds */") = prints 42 := by decide +kernel
example : result (substitute plain "len(row) - 4" "len(row) - 1") native = prints 42 :=
  by decide +kernel

-- Lower and upper endpoints, missing endpoints and a write in main.
example : result caller (substitute helper "xs[i]" "len(xs[i:])") = prints 1 := by decide +kernel
example : result caller (substitute helper "xs[i]" "len(xs[:i])") = prints 2 := by decide +kernel
example : stopping plain (substitute native "xs[i]" "len(xs[i:])") =
    some (("/p/helper.thor",77,83),1) := by decide +kernel
example : stopping plain (substitute native "xs[i]" "len(xs[:i])") =
    some (("/p/helper.thor",77,83),1) := by decide +kernel
example : Calibration.trial (substitute write tag "") 100 150 = some [] := by decide +kernel
example : Calibration.trial (substitute write "len(a) - 3" "len(a) - 1") 100 150 =
    some [] := by decide +kernel

-- Static diagnostics point at the bad operand or the closing bracket
-- for a reversed pair. No successful run or dynamic trap is required.
def constant (expr : String) :=
  "package main /*odin-bounds*/\nmain :: proc() {\n a ~:= make([]int, 2)\n " ++ expr ++ "\n}\n"
def causeAt (lo hi : Nat) : Cause :=
  ⟨"check","index-sequence",("/p/main.thor",lo,hi),[]⟩

theorem staticWrite : Calibration.refusal (constant "a[-1] = 1") 100 =
    some (causeAt 71 73) := by decide +kernel
example : Calibration.refusal (constant "a[1 - 2] = 1") 100 = some (causeAt 71 76) :=
  by decide +kernel
example : Calibration.refusal (constant "n := len(a[:-1])") 100 = some (causeAt 81 83) :=
  by decide +kernel
example : Calibration.refusal (constant "n := len(a[1:0])") 100 = some (causeAt 82 83) :=
  by decide +kernel
example : Calibration.refusal (constant "n := len(a[12 : 1 + 1  ])") 100 = some (causeAt 85 90) :=
  by decide +kernel
example : Calibration.trial (substitute (constant "a[-1] = 1") tag "") 100 150 =
    some [] := by decide +kernel
example : Calibration.refusal write 100 = none := by decide +kernel
example : Calibration.trial write 100 150 = none := by decide +kernel
example : Stops.trap (constant "a[-1] = 1") 100 150 = none := by decide +kernel

variable {t : Tools} {more : Source} {a : Attempt}

theorem blocked {act} (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : supports t (constant "a[-1] = 1") act) :
    ∃ ds : List Notice, ∃ log n, ds.map cause = [causeAt 71 73] ∧
      OriginalReport (ask (constant "a[-1] = 1") act) ds ∧
      Client.Exit t.processor a (ask (constant "a[-1] = 1") act) (.refused ds) log n ∧
      Client.Refused log n :=
  Calibration.blocked staticWrite correct platform fair member ready

theorem trapBuild (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t write .build) :
    ∃ y s image, Client.Exit t.processor a (ask write .build) (.done y) s 0 ∧
      s.published = [image] ∧ Stops.Bounds t a y image [] blame 1 :=
  Stops.built trap correct platform fair ready

theorem trapRun (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t write .run) :
    ∃ y s child last, Client.Exit t.processor a (ask write .run) (.done y) s 0 ∧
      s.children = [child] ∧ Stops.Bounds t a y child.image [] blame 1 ∧
      (∃ binary, t.processor.build a.platform Revision.sources Native.buildArgs = some binary ∧
        Native.Prefix t.processor (t.processor.start (Native.initial Revision.sources a
          (ask write .run) binary)) (Native.empty (ask write .run)) last s) ∧
      ∀ o, t.processor.execute a.platform child.image (initial [] []) o →
        (∃ code, t.processor.resume last child o code) ∧
        ∀ code, t.processor.resume last child o code → ∃ n, code = some n ∧ n ≠ 0 :=
  Stops.ran trap correct platform fair ready

theorem trapVet (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t write .vet) :
    ∃ y s report, Client.Exit t.processor a (ask write .vet) (.done y) s 0 ∧
      s.reports = [report] ∧ report.verdict ≠ .unsafeCode :=
  Stops.vetted trap correct platform fair ready

end Production.Standard.Packages.Migration
