import P3GeneralLabelCases
import P3GeneralFieldCases
import P3GeneralReplayChecks
import P3GeneralLabelProofs

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


-- Both readers must agree on the zero string. A nonempty literal
-- substituted for it still fails the checked result rule.
theorem emptyReaders :
    Compare.same (Compare.priorReplay label_empty) (Compare.fresh label_empty) = true ∧
    Compare.fresh label_empty = some (printed ["0"]) := by decide +kernel

theorem borrowedReaders :
    let fs := fieldChange label_empty "\"\"" "\"abc\""
    Compare.priorReplay fs = none ∧ Compare.fresh fs = none := by decide +kernel

theorem textBorrowedReturns :
    [fieldChange label_formatted "return f\"|{s}|\"" "return s",
     fieldChange label_simple "f\"n={n}\"" "\"literal\"",
     fieldChange label_alias "x :=" "x ~:=",
     fieldChange label_named "return x" "defer delete(x); return x",
     fieldChange label_deferred "defer delete(x); " "",
     fieldChange label_deferred "defer delete(x);" "if n > 0 { delete(x) };",
     fieldChange label_paid "delete(a);" "delete(a); delete(a);"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem textMisplacedCleanup :
    [fieldChange label_cleanup "f\"len={i}\"" "f\"len={x}\"",
     fieldChange label_alter "f\"a{s}\"" "s",
     fieldChange label_clone "strings.clone(s)" "s",
     fieldChange label_branch "f\"neg.{n}\"" "\"negative\"",
     fieldChange label_early "f\"({x})\"" "x",
     fieldChange label_forward "return label(n)" "x := label(n); return f\"{x}\"",
     fieldChange label_stage "f\"v{n}\"" "a := f\"{n}\"; return f\"{a}\""].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem textBorrowedCleanup :
    [fieldChange label_payboth "v := b ? f\"ok\" : f\"no\"; delete(v)" "v := b ? s : s; delete(v)",
     fieldChange label_payboth "v := b ? f\"ok\" : f\"no\"; delete(v)" "v := b ? f\"ok\" : s; delete(v)",
     fieldChange label_payboth "v := b ? f\"ok\" : f\"no\"; delete(v)" "v := f\"ok\"; defer delete(v); b2 := v; delete(b2)",
     fieldChange label_payboth "v := b ? f\"ok\" : f\"no\"; delete(v)" "v := f\"ok\"; delete(v); defer delete(v)",
     fieldChange label_payboth "v := b ? f\"ok\" : f\"no\"; delete(v)" "v := f\"ok\"; if b { delete(v) }; delete(v)",
     fieldChange label_payboth "v := b ? f\"ok\" : f\"no\"; delete(v)" "v := f\"ok\"; if b { return f\"fail\" }; delete(v)",
     fieldChange label_payboth "v := b ? f\"ok\" : f\"no\"; delete(v)" "v := f\"ok\"; defer delete(v); delete(v)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

def labelObservation (fs : Files) := confirm api requested host (input fs .build) 4800

-- The same bytes are materialized on the host and consumed on the
-- target. Neither zero substitution nor transposed arguments agree.
theorem textObservations :
    labelObservation label_hostselect ≠ some (printed ["negative other 20"]) ∧
    labelObservation label_hostclone ≠ some (printed [""]) ∧
    labelObservation label_capture2 ≠ some (printed ["||"]) ∧
    labelObservation label_multi ≠ some (printed ["right left"]) ∧
    labelObservation label_early ≠ some (printed ["(item 1) (item -1)"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
