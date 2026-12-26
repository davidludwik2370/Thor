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
def reversed : Files := [("main.thor",include_str "fixtures/contract-product-order/main.thor")]

-- The second field has the earlier allocation. Both have their own
-- cleanup obligation even though their types and field widths coincide.
theorem constructorOrder :
    observation reversed = some (printed ["3","2"],
      [(0,0,[]),(0,2,[("r.first",2,0),("r.second",1,0)])]) := by decide +kernel

def reorderedTerms : Files := fieldChange reversed
  ".return_owned(r.second), .return_owned(r.first)" ".return_owned(r.first), .return_owned(r.second)"

theorem promiseOrder :
    observation reorderedTerms = some (printed ["3","2"],
      [(0,0,[]),(0,2,[("r.first",2,0),("r.second",1,0)])]) := by decide +kernel

def distorted : Option (List Bool) := do
  let r ← inspectSource host (input reversed .build) 250
  let [_,v] := r.frames | none
  let f := v.frame
  let [(c,x),(d,y)] := f.outputs | none
  let accept := fun g => Visit.checked {v with frame := g}
  return [accept f, !accept {f with outputs := [(c,x)]},
    !accept {f with outputs := [(c,x),(d,x)]},
    !accept {f with outputs := [(c,x),(c,y)]}, !accept {f with later := []}]

theorem independent : distorted = some (List.replicate 5 true) := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Products.Tests
