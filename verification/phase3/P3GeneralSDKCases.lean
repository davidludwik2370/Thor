import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 125000000

def sdk_names : Files := [("main.thor",include_str "fixtures/sdk-names/main.thor")]
def sdk_slice : Files := [("main.thor",include_str "fixtures/sdk-slice/main.thor")]
def sdk_order : Files := [("main.thor",include_str "fixtures/sdk-order/main.thor")]
def sdk_read : Files := [("main.thor",include_str "fixtures/sdk-read/main.thor")]
def sdk_dual : Files := [("main.thor",include_str "fixtures/sdk-dual/main.thor")]
def sdk_multi : Files := [("helper.thor",include_str "fixtures/sdk-multi/helper.thor"),
    ("main.thor",include_str "fixtures/sdk-multi/main.thor")]

theorem invocationsSDK :
    Obligations sdk_names (printed ["wild true 7","10","shadow 23"]) ∧
    Obligations sdk_slice (printed ["[1, 4, 3, 2, 5]","[5, 2, 3, 4, 1]","9"]) ∧
    Obligations sdk_order (printed ["0","4","[5, 2, 7, 4]","1","3","9"]) ∧
    Obligations sdk_read (printed ["-9223372036854775803","6"]) ∧
    Obligations sdk_dual (printed ["3"]) ∧
    Obligations sdk_multi (printed ["outer","[10, 9, 7] 26"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

def sdk_mixed : Files := [("main.thor",include_str "fixtures/sdk-mixed/main.thor")]

def reducedLine : Flow.Answer :=
  let lines := printed ["10 0","9"]
  {lines with output := [Effect.io "stdout" (ThorFrontResolve.spelling "10 0\n"),
    Effect.io "stdout" (ThorFrontResolve.spelling "sum="),
    Effect.io "stdout" (ThorFrontResolve.spelling "9\n")]}

theorem orderedServices :
    Obligations sdk_mixed reducedLine ∧
    execution sdk_order = some (printed ["0","4","[5, 2, 7, 4]","1","3","9"]) ∧
    execution sdk_order ≠ some (printed ["4","0","[5, 2, 7, 4]","1","3","9"]) ∧
    execution sdk_slice = some (printed ["[1, 4, 3, 2, 5]","[5, 2, 3, 4, 1]","9"]) ∧
    execution sdk_slice ≠ some (printed ["[1, 2, 3, 4, 5]","[5, 4, 3, 2, 1]","9"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
