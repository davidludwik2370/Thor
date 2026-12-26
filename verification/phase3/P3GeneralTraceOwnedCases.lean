import P3GeneralTraceRoundTrip

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
set_option autoImplicit false

set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

theorem owners :
    digest ct_owned = some (printed ["4"],3,2,2) ∧
    digest ct_relay = some (printed ["3"],3,2,1) ∧
    digest ct_direct = some (printed [],3,0,1) ∧
    digest ct_ret = some (printed ["4"],2,1,1) := by decide +kernel

theorem movement :
    digest ct_moved = some (printed ["3"],3,3,4) ∧
    digest ct_deferred = some (printed ["2"],2,2,1) ∧
    digest ct_inner = some (printed ["3","1"],2,2,1) := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
