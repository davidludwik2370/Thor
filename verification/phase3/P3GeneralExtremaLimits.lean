import P3GeneralExtremaCases
import P3GeneralFieldCases
import P3GeneralExtremaProofs

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


-- Each edit is also checked against original-byte diagnostics from all
-- three commands. Failure of formation alone is not a rejection proof.
theorem invalidExpansion :
    [fieldChange ext_single "**[1]int{-4}" "**[0]int{}",
     fieldChange ext_many "**a, 0" "..a, 0",
     fieldChange ext_single "**[1]int{-4}" "**[]int{-4}",
     fieldChange ext_nested "..a)" "..a, 9)",
     fieldChange ext_nested "..a)" "..a, ..a)",
     fieldChange ext_single "min(..values)" "min(**values)",
     fieldChange ext_late "..a[:]" "..a"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem invalidCandidate :
    [fieldChange ext_floats "min(2, ..xs)" "min(false, ..xs)",
     fieldChange ext_zero "[]f32{0, -0.0}" "[]bool{true, false}",
     fieldChange ext_floats "min(2, ..xs)" "min(i8(2), ..xs)",
     fieldChange ext_words "127}" "32768}",
     fieldChange ext_many "max(**a, **b)" "max(**a, **[2]f32{1, 3})"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

def reduceResult (fs : Files) := confirm api requested host (input fs .build) 4800

-- These alternate observations correspond to reading a fixed argument
-- too late, running in the wrong order, evaluating a type witness, eager
-- fallback, losing a zero sign and replacing a borrowed key with zero.
theorem reductionObservations :
    reduceResult ext_late ≠ some (printed ["90 90 true"]) ∧
    reduceResult ext_ordered ≠ some (printed ["9 true 4123"]) ∧
    reduceResult ext_types ≠ some (printed ["true 1"]) ∧
    reduceResult ext_branch ≠ some (printed ["7 2 12"]) ∧
    reduceResult ext_zero ≠ some (printed ["0 0 0 0"]) ∧
    reduceResult ext_text ≠ some (printed [" rose true"]) := by decide +kernel

end Production.Standard.General.Reference.Surface.Tests
