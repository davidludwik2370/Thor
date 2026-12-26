import P3GeneralFormatCases
import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000


-- These mutations withhold a successful reading. An unsupported
-- allocator, in particular, is not a promise of native rejection.
def formatStops (fs : Files) (x y : String) : Bool :=
  let changed := fieldChange fs x y
  changed != fs && (openMain changed).isNone

theorem formatSelectionStops :
    formatStops fh_int "42" "\"tag\"" ∧
    formatStops fh_group "3_456_789" "false" ∧
    formatStops fh_first "width=mark(5)" "width=true" ∧
    formatStops fh_first "value=mark(123)" "value=mark(123), width=3" ∧
    formatStops fh_last "mark(123), mark(5)" "value=mark(123), mark(5)" ∧
    formatStops fh_int "align=.Center" "align=.Unknown" := by
  decide +kernel

theorem formatPolicyStops :
    formatStops fh_int "out ~:= f.format(42, grouping=true" "runtime := true; out ~:= f.format(42, grouping=runtime" ∧
    formatStops fh_int "width=5" "width=5, unrelated=2" ∧
    formatStops fh_int "fill='■'" "fill=\"!\"" ∧
    formatStops fh_spec "verb='x'" "verb='Q'" ∧
    formatStops fh_spec "precision=-1, " "" ∧
    formatStops fh_spec "zero=true" "zero=1" ∧
    formatStops fh_spec "42, false" "42, true" := by
  decide +kernel

theorem formatScopeStops :
    formatStops fh_implicit "format.format(40)" "format.format()" ∧
    formatStops fh_int "f.format" "f.other" ∧
    formatStops fh_group "group_integer(3_456_789)" "group_integer(3_456_789, width=3)" ∧
    formatStops fh_int "import f \"thor:format\"" "import f \"thor:basic\"" ∧
    formatStops fh_int "out ~:=" "f := 3; out ~:=" ∧
    formatStops fh_spec "width=8" "width=8, allocator=context.allocator" := by
  decide +kernel

theorem formatWrongOutput :
    Compare.fresh fh_first ≠ some (printed ["123","5","..123"]) ∧
    Compare.fresh fh_inner ≠ some (printed ["6","123","123","   123"]) ∧
    Compare.fresh fh_hex ≠ some (printed ["00x0002A"]) ∧
    Compare.fresh fh_quote ≠ some (printed ["  A"]) ∧
    Compare.fresh fh_conditional ≠ some (printed ["7","__true"]) := by
  decide +kernel

-- Evaluation of the second expression remains visible even when
-- rendering traps on the first. Keep the width's own source range.
theorem formatBadWidth :
    Compare.fresh (fieldChange fh_first "width=mark(5)" "width=mark(-5)") =
      some { printed ["-5","123"] with result := .trapped ("/p/main.thor",165,173) "width" } := by
  decide +kernel

def formatExpired : Files := fieldChange fh_recycle
  "out ~:= f.format(copy)\n    delete(source)" "delete(source)\n    out ~:= f.format(copy)"

def formatPath : List Site := [
  ("/p/main.thor",87,108), ("/p/main.thor",77,83), ("/p/main.thor",121,127),
  ("/p/main.thor",113,117), ("/p/main.thor",132,146), ("/p/main.thor",132,146),
  ("/p/main.thor",168,172), ("/p/main.thor",168,172)]

-- Loading a header succeeds. The format operation still has to read
-- the bytes behind it. Only the model examines the invalid read.
theorem formatChecksInput :
    ∃ m : Main, openMain formatExpired = some m ∧
      Vetting.Failure (Flow.memory m.project.machine) formatPath ∧
      ¬ Vetting.Safe (Flow.memory m.project.machine) := by
  have bad : (openMain formatExpired).bind (fun m => Flow.violation 1500 (start m) []) =
      some formatPath := by decide +kernel
  obtain ⟨m,built,path⟩ := Option.bind_eq_some_iff.mp bad
  have entered : Vetting.Reach (Flow.memory m.project.machine) (start m) [] :=
    .start ⟨[],[],Flow.emptyInput,inputs m [] []⟩
  have failAt := Flow.failed entered path
  exact ⟨m,built,failAt,fun ok => Vetting.incompatible ok failAt⟩

end Production.Standard.General.Reference.Surface.Tests
