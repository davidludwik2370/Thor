import P3GeneralTraceRoundTrip

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
set_option autoImplicit false

set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

theorem views :
    digest ct_view = some (printed ["13"],2,2,3) ∧
    digest ct_both = some (printed ["45"],2,2,5) ∧
    digest ct_cross = some (printed ["10"],3,2,3) := by decide +kernel

theorem composed :
    digest ct_exclusive = some (printed ["5","5"],3,2,4) ∧
    digest ct_protect = some (printed ["0"],2,2,2) ∧
    digest ct_nested = some (printed ["17"],5,2,5) := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
