import P3GeneralProductCommandCases
import P3GeneralProductControls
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
def bareResults : Files := [("main.thor",include_str "fixtures/contract-product-bare/main.thor")]
def nestedResults : Files := [("main.thor",include_str "fixtures/contract-product-nested/main.thor")]
def explicitResults : Files := [("main.thor",include_str "fixtures/contract-product-explicit/main.thor")]
def branchResults : Files := [("main.thor",include_str "fixtures/contract-product-branch/main.thor")]
def shadowResults : Files := [("main.thor",include_str "fixtures/contract-product-shadow/main.thor")]
def swapResults : Files := [("main.thor",include_str "fixtures/contract-product-swap/main.thor")]
def replaceResults : Files := [("main.thor",include_str "fixtures/contract-product-replace/main.thor")]
def passResults : Files := [("main.thor",include_str "fixtures/contract-product-pass/main.thor")]

def viewOwner := [(0,0,[]),(1,1,[("part",1,8),("saved",2,0)])]
def fieldOwner := [(0,0,[]),(1,1,[("result.inner.data",2,0),("result.part",1,8)])]

-- A defer sees the initialized slot even when registered before assignment.
theorem bareSlots :
    observation bareResults = some (printed ["2","31","47"],viewOwner) := by decide +kernel

-- Explicit return stores both values before either deferred read.
theorem assignedBeforeCleanup :
    observation explicitResults = some (printed ["4","2","31","47"],viewOwner) := by decide +kernel

theorem fieldByField :
    observation nestedResults = some (printed ["17","31","47"],fieldOwner) := by decide +kernel

-- The second call takes the early exit through the other view.
theorem branchSlots :
    observation branchResults = some (printed ["23","31","47"],
      viewOwner ++ [(1,1,[("part",1,0),("saved",3,0)])]) := by decide +kernel

theorem firstCommands :
    Commands bareResults (printed ["2","31","47"]) ∧
    Commands explicitResults (printed ["4","2","31","47"]) ∧
    Commands nestedResults (printed ["17","31","47"]) ∧
    Commands branchResults (printed ["23","31","47"]) := by
  refine ⟨ordinary ?_ ?_ bareSlots,ordinary ?_ ?_ assignedBeforeCleanup,
    ordinary ?_ ?_ fieldByField,ordinary ?_ ?_ branchSlots⟩ <;> decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Products.Tests
