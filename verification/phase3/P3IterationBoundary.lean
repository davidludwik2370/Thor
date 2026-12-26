import P3IterationCases

namespace Production.Standard.Packages.Trips
open PartC Calls Flow
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 180000000

-- The header length alone is not a reason for rejection. Only the
-- third computation ever binds the next index. A trap leaves the
-- active allocation in place, unlike both normal unwinding paths.
theorem breakEarly : Calibration.trial (over "break") 200 6000 =
    some (output [127]) := by decide +kernel

theorem leaveEarly : Calibration.trial (over "return") 200 6000 =
    some (output [127]) := by decide +kernel

theorem oneTooMany : Stops.trap (over "continue") 200 6000 Iteration.overflow =
    some (output [127],site (82,84),1) := by decide +kernel

end Production.Standard.Packages.Trips
