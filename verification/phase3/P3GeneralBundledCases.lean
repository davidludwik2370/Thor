import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 125000000

def poly_pure_callbacks : Files := [("demo.thor",include_str "pure_callbacks.thor")]
def poly_implicit_returns : Files := [("demo.thor",include_str "implicit_returns.thor")]

theorem bundledCallbacks :
    Obligations poly_pure_callbacks (printed ["compile time: 49","runtime square: 64","runtime triple: 24"]) ∧
    Obligations poly_implicit_returns (printed ["20 24 28"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
