import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 125000000

def poly_basic : Files := [("main.thor",include_str "fixtures/poly-basic/main.thor")]
def poly_scalar : Files := [("main.thor",include_str "fixtures/poly-scalar/main.thor")]
def poly_skip : Files := [("main.thor",include_str "fixtures/poly-skip/main.thor")]
def poly_forward : Files := [("main.thor",include_str "fixtures/poly-forward/main.thor")]
def poly_multi : Files := [("helper.thor",include_str "fixtures/poly-multi/helper.thor"),
    ("main.thor",include_str "fixtures/poly-multi/main.thor")]

theorem inferredCalls :
    Obligations poly_basic (printed ["4 true 12 3 false"]) ∧
    Obligations poly_scalar (printed ["true 12 4"]) ∧
    Obligations poly_skip (printed ["1 false"]) ∧
    Obligations poly_forward (printed ["2 true"]) ∧
    Obligations poly_multi (printed ["14 false"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
