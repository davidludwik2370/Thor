import P3GeneralTraceRoundTrip

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
set_option autoImplicit false

set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

theorem decisions :
    digest ct_conditional = some (printed ["true"],2,2,6) ∧
    digest ct_two = some (printed ["false true"],3,4,12) ∧
    digest ct_negative = some (printed ["true"],2,2,6) := by decide +kernel

theorem skipped :
    digest ct_discard = some (printed ["2"],2,2,5) ∧
    digest ct_unused = some (printed ["9"],1,0,0) ∧
    digest ct_noalloc = some (printed ["0"],2,2,2) := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
