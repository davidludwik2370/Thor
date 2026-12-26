import P3GeneralProductNamedCases
namespace Production.Standard.General.History.SourcePlace.Calls.Products.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open General.Reference.ClosedTests (api requested)

set_option synthInstance.maxSize 512

-- A nested binding shadows the spelling, not the result declaration.
theorem originalSlot :
    observation shadowResults = some (printed ["1","2","31","47"],viewOwner) := by decide +kernel

-- The nil field has length zero. Both right sides must be captured
-- before the first write, including when both fields hold owners.
theorem parallelSwap :
    observation swapResults = some (printed ["0","3","2"],
      [(0,0,[]),(0,2,[("r.first",2,0),("r.second",1,0)])]) := by decide +kernel

-- Replacing one header leaves the old backing live through its copy.
theorem replacement :
    observation replaceResults = some (printed ["31","47"],fieldOwner) := by decide +kernel

theorem parallelSlots :
    observation passResults = some (printed ["31","47"],viewOwner) := by decide +kernel

theorem secondCommands :
    Commands shadowResults (printed ["1","2","31","47"]) ∧
    Commands swapResults (printed ["0","3","2"]) ∧
    Commands replaceResults (printed ["31","47"]) ∧
    Commands passResults (printed ["31","47"]) := by
  refine ⟨ordinary ?_ ?_ originalSlot,ordinary ?_ ?_ parallelSwap,
    ordinary ?_ ?_ replacement,ordinary ?_ ?_ parallelSlots⟩ <;> decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Products.Tests
