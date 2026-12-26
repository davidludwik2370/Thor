import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 125000000

def poly_order : Files := [("main.thor",include_str "fixtures/poly-order/main.thor")]
def poly_chain : Files := [("main.thor",include_str "fixtures/poly-chain/main.thor")]
def poly_active : Files := [("main.thor",include_str "fixtures/poly-active/main.thor")]

theorem routedCalls :
    Obligations poly_order (printed ["2","7","9"]) ∧
    Obligations poly_chain (printed ["12"]) ∧
    Obligations poly_active (printed ["3","4","5"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

-- Named placement preserves the source's order and cardinality.
theorem alteredArguments :
    execution poly_order = some (printed ["2","7","9"]) ∧
    execution poly_active = some (printed ["3","4","5"]) ∧
    execution poly_order ≠ some (printed ["7","2","9"]) ∧
    execution poly_order ≠ some (printed ["2","7","2","7","9"]) ∧
    execution poly_active ≠ some (printed ["4","3","5"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
