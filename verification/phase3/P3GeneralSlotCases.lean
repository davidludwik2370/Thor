import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 125000000

def poly_alias : Files := [("main.thor",include_str "fixtures/poly-alias/main.thor")]
def poly_switch : Files := [("main.thor",include_str "fixtures/poly-switch/main.thor")]
def poly_rotate : Files := [("main.thor",include_str "fixtures/poly-rotate/main.thor")]

theorem changingTargets :
    Obligations poly_alias (printed ["8 12 21"]) ∧
    Obligations poly_switch (printed ["10 5","3"]) ∧
    Obligations poly_rotate (printed ["8","16","8"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

-- A snapshot is distinct from a later read of the overwritten place.
-- The deferred expression reads its captured place at block exit.
theorem alteredTargets :
    execution poly_alias = some (printed ["8 12 21"]) ∧
    execution poly_switch = some (printed ["10 5","3"]) ∧
    execution poly_rotate = some (printed ["8","16","8"]) ∧
    execution poly_alias ≠ some (printed ["12 12 21"]) ∧
    execution poly_switch ≠ some (printed ["10 5","6"]) ∧
    execution poly_rotate ≠ some (printed ["8","8","8"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
