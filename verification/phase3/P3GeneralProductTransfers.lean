import P3GeneralProductCases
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

theorem separateCalls :
    observation repeated = some (printed ["31","47","59"],
      [(0,0,[]),(1,1,[("part",1,8),("saved",2,0)]),(1,1,[("part",2,8),("saved",3,0)])]) := by
  decide +kernel

theorem onward :
    observation throughMove = some (printed ["31","47"],
      [(0,0,[]),(1,1,[("part",1,8),("saved",2,0)]),(1,1,[("",2,0)])]) := by decide +kernel

-- This combination of .take and multiple results is a specification
-- test. The local compiler classifies data as borrowed here.
theorem mixedTransfer :
    observation handoff = some (printed ["31","47"],
      [(0,0,[]),(2,1,[("part",1,8),("saved",2,0)])]) := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Products.Tests
