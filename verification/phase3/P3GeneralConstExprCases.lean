import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 125000000

def initval_chain : Files := [("main.thor",include_str "fixtures/initval-chain/main.thor")]
def initval_after : Files := [("main.thor",include_str "fixtures/initval-after/main.thor")]
def initval_nested : Files := [("main.thor",include_str "fixtures/initval-nested/main.thor")]
def initval_concat : Files := [("main.thor",include_str "fixtures/initval-concat/main.thor")]
def initval_squares : Files := [("main.thor",include_str "fixtures/initval-squares/main.thor")]
def initval_visits : Files := [("main.thor",include_str "fixtures/initval-visits/main.thor")]
def initval_none : Files := [("main.thor",include_str "fixtures/initval-none/main.thor")]
def initval_grouped : Files := [("main.thor",include_str "fixtures/initval-grouped/main.thor")]
def initval_assert : Files := [("main.thor",include_str "fixtures/initval-assert/main.thor")]
def initval_lazy : Files := [("main.thor",include_str "fixtures/initval-lazy/main.thor")]
def initval_multi : Files := [("helper.thor",include_str "fixtures/initval-multi/helper.thor"),
    ("main.thor",include_str "fixtures/initval-multi/main.thor")]
def initval_rem : Files := [("main.thor",include_str "fixtures/initval-rem/main.thor")]
def initval_typed : Files := [("main.thor",include_str "fixtures/initval-typed/main.thor")]
def initval_alias : Files := [("main.thor",include_str "fixtures/initval-alias/main.thor")]
def initval_fromcall : Files := [("main.thor",include_str "fixtures/initval-fromcall/main.thor")]

theorem dependentConstants :
    Obligations initval_chain (printed ["9"]) ∧
    Obligations initval_after (printed ["9"]) ∧
    Obligations initval_nested (printed ["9"]) ∧
    Obligations initval_lazy (printed ["true"]) ∧
    Obligations initval_multi (printed ["4 6"]) ∧
    Obligations initval_assert (printed ["4"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem hostRows :
    Obligations initval_squares (printed ["[0, 4, 16, 36, 64]"]) ∧
    Obligations initval_visits (printed ["[5, 8] 5 2"]) ∧
    Obligations initval_none (printed ["0"]) ∧
    Obligations initval_grouped (printed ["[3, 5, 7, 9]"]) ∧
    Obligations initval_fromcall (printed ["[4, 6, 8, 10]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem hostArrays :
    Obligations initval_concat (printed ["[2, 4, -1, 8] 4 2"]) ∧
    Obligations initval_rem (printed ["[-1, 0, -2, -1, 0, 1, 2, 0] -1 1"]) ∧
    Obligations initval_typed (printed ["[3, 5, 7] 7"]) ∧
    Obligations initval_alias (printed ["[10, 4, 6] [2, 4, 6]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem changedConstants :
    execution initval_squares = some (printed ["[0, 4, 16, 36, 64]"]) ∧
    execution initval_squares ≠ some (printed ["[0, 4, 16, 36, 64, 100]"]) ∧
    execution initval_multi.reverse = some (printed ["4 6"]) ∧
    execution initval_multi ≠ some (printed ["4 4"]) ∧
    execution initval_rem = some (printed ["[-1, 0, -2, -1, 0, 1, 2, 0] -1 1"]) ∧
    execution initval_rem ≠ some (printed ["[2, 0, 1, 2, 0, 1, 2, 0] 2 1"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
