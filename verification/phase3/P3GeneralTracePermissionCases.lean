import P3GeneralTracePermissions
import P3GeneralTraceRoundTrip
import P3GeneralContractLimits

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000
def capped : Files := [("main.thor", include_str "fixtures/contract-surface-capped/main.thor")]
def cappedPair : Files := [("main.thor", include_str "fixtures/contract-surface-capped-pair/main.thor")]
def inspectPermissions (fs : Files) : Option (List (Option (List Bool) × List Bool)) := do
  let r ← examine fs
  return r.frames.map fun (frame : Sample) => (frame.unit.summary.map (fun s => s.demands.map fun d =>
    decide (d.clause.kind = .write)),frame.frame.inputs.map fun arg => arg.path.allocation.mutable)

theorem limited :
    digest capped = some (printed ["31","31","31"],5,2,5) ∧
    inspectPermissions capped =
      some [(none,[]),(some [false],[false]),(some [false],[false]),
        (some [false],[true]),(some [false],[false])] := by decide +kernel

-- The permissions follow each binder even when both actuals name the
-- same storage. Requiring a writable source changes that input alone.
theorem differentModes :
    digest cappedPair = some (printed ["17","17"],3,4,9) ∧
    inspectPermissions cappedPair = some [(none,[]),
      (some [false,true],[false,true]),(some [false,true],[false,true])] ∧
    inspectPermissions (fieldChange cappedPair "#ro src" "#mut src") =
      some [(none,[]),(some [true,true],[true,true]),(some [true,true],[true,true])] := by
  decide +kernel

theorem unchangedObligations :
    contractIssue (fieldChange capped ".write(xs)" ".take(xs)") = some "link" ∧
    contractIssue (fieldChange capped ".write(xs)" ".exclusive(xs)") = some "link" ∧
    (examine (fieldChange capped "return alias[0]" "alias[0] = 4; return alias[0]")).isNone ∧
    (examine (fieldChange cappedPair "#mut dst" "#ro dst")).isNone := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
