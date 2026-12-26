import P3GeneralReplayChecks
import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000



def bv_before : Files := [("main.thor",include_str "fixtures/block-visibility-before/main.thor")]
def bv_block : Files := [("main.thor",include_str "fixtures/block-visibility-block/main.thor")]
def bv_loop : Files := [("main.thor",include_str "fixtures/block-visibility-loop/main.thor")]
def bv_branch : Files := [("main.thor",include_str "fixtures/block-visibility-branch/main.thor")]
def bv_switch : Files := [("main.thor",include_str "fixtures/block-visibility-switch/main.thor")]
def bv_capture : Files := [("main.thor",include_str "fixtures/block-visibility-capture/main.thor")]
def bv_record : Files := [("main.thor",include_str "fixtures/block-visibility-record/main.thor")]
def bv_inner : Files := [("main.thor",include_str "fixtures/block-visibility-inner/main.thor")]

theorem blockVisibility :
    Obligations bv_before (printed ["5","3"]) ∧
    Obligations bv_block (printed ["8","2"]) ∧
    Obligations bv_branch (printed ["9","2"]) ∧
    Obligations bv_switch (printed ["2","3"]) := by
  refine ⟨fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_⟩ <;> decide +kernel

theorem blockShadowing :
    Obligations bv_loop (printed ["7","8","3"]) ∧
    Obligations bv_record (printed ["Pair{x = 1, y = 2}","Pair{y = 5, x = 6}"]) ∧
    Obligations bv_capture (printed ["7","3"]) ∧
    Obligations bv_inner (printed ["2","6"]) := by
  refine ⟨fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_⟩ <;> decide +kernel

-- Mutation controls distinguish a different value with the same
-- program shape from a missing interpretation.
theorem blockBoundaries :
    Compare.fresh bv_before ≠ some (printed ["3","3"]) ∧
    Compare.fresh bv_inner ≠ some (printed ["6","6"]) ∧
    Compare.fresh bv_record ≠ some (printed ["Pair{y = 1, x = 2}","Pair{y = 5, x = 6}"]) ∧
    (openMain (fieldChange bv_block "k :: 8" "k :: 8; k :: 6")).isNone ∧
    (openMain (fieldChange bv_before "step :: 4" "step :: k")).isNone ∧
    (openMain (fieldChange bv_before "fmt.println(k)\n    k :: 3" "fmt.println(step)\n    k :: 3")).isNone := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
