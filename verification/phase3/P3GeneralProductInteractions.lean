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

def sharedParent : Files := fieldChange fromRecord "b=Left{data=y}" "b=Left{data=x}"
def wrongRoute : Files := fieldChange sharedParent "p.a.data[1:]" "p.b.data[1:]"

-- The two references now have identical ranges and generations. Only
-- the source path separates them. Test both sides of that distinction.
theorem provenance :
    observation sharedParent = some (printed ["31"],[(0,0,[]),(2,0,[("rest.data",1,8)])]) ∧
    diagnosis wrongRoute = some "wrong result parent" ∧ observation wrongRoute = none := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def deferredLocal := fieldChange splitPack "return xs"
  "tmp := make([]int, 1)\n    defer delete(tmp)\n    return xs"
def deferredResult := fieldChange splitPack "return xs[1:], make([]int, 2)"
  "tmp := make([]int, 2)\n    defer delete(tmp)\n    return xs[1:], tmp"
def retainedResult := fieldChange deferredResult "defer delete(tmp)" ""

theorem cleanupBoundary :
    observation deferredLocal = some (printed ["31","47"],
      [(0,0,[]),(1,1,[("part",1,8),("saved",3,0)])]) ∧
    observation retainedResult = observation splitPack ∧
    diagnosis deferredResult = some "history stopped" ∧ observation deferredResult = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

-- Releasing all allocations does not imply compliance with .read.
def changedInput := fieldChange splitPack "return xs" "xs[1] = 23\n    return xs"
def checkedInputs (fs : Files) : Option (List Bool) := do
  let p ← program host (input fs .build)
  let (zs,_) ← Replay.walk (project p) 250 (beginAt p)
  let visits ← (calls p zs).mapM (measure p zs)
  return visits.map Visit.checked

theorem readEffect :
    diagnosis changedInput = some "empty" ∧ checkedInputs changedInput = some [true,false] ∧
    observation changedInput = none ∧ checkedInputs splitPack = some [true,true] := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Products.Tests
