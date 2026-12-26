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
def partialResults : Files := [("main.thor",include_str "fixtures/contract-product-partial/main.thor")]
def resetResults : Files := [("main.thor",include_str "fixtures/contract-product-reset/main.thor")]

-- The first owner ends in this frame. The published result must use
-- the new generation, not the owner originally placed in the slot.
theorem replacedAfterCleanup :
    observation resetResults = some (printed ["2","31","47"],
      [(0,0,[]),(1,1,[("part",1,8),("saved",3,0)])]) := by decide +kernel

-- A nil sibling neither owns storage nor prevents use and cleanup
-- of the already initialized field before the parallel assignments.
theorem partialCleanup :
    observation partialResults = some (printed ["0","1","3","2"],
      [(0,0,[]),(0,2,[("r.first",3,0),("r.second",2,0)])]) := by decide +kernel

theorem cleanupCommands :
    Commands resetResults (printed ["2","31","47"]) ∧
    Commands partialResults (printed ["0","1","3","2"]) := by
  refine ⟨ordinary ?_ ?_ replacedAfterCleanup, ordinary ?_ ?_ partialCleanup⟩ <;> decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Products.Tests
