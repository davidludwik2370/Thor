import P3GeneralProductEvidence
import P3GeneralMixedCases
namespace Production.Standard.General.History.SourcePlace.Calls.Products.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open General.Reference.ClosedTests (api requested)

def splitPack : Files := [("main.thor",include_str "fixtures/contract-product-returns/main.thor")]
def inRecord : Files := [("main.thor",include_str "fixtures/contract-product-fields/main.thor")]
def fromRecord : Files := [("main.thor",include_str "fixtures/contract-product-paths/main.thor")]

def handoff : Files := [("main.thor",include_str "fixtures/contract-product-handoff/main.thor")]
def repeated : Files := [("main.thor",include_str "fixtures/contract-product-twice/main.thor")]
def throughMove : Files := [("main.thor",include_str "fixtures/contract-product-relay/main.thor")]

set_option synthInstance.maxSize 512

def observation (fs : Files) : Option (Flow.Answer × List (Nat × Nat × List (String × Nat × Nat))) := do
  let r ← inspectSource host (input fs .build) 250
  return (r.receipt.answer,r.frames.map fun z =>
    (z.frame.inputs.length,(Agreement.receipts z.unit.ports.summary z.frame).length,
     z.frame.outputs.map fun (c,a) => (c.name,a.allocation.base.generation,a.allocation.base.offset)))

def labelsOf (fs : Files) : Option (List (String × Nat × Nat) × List (String × Nat × Nat)) := do
  let d ← selected host (input fs .build) "split"
  return (d.inputs.map fun v => (v.label.name,v.position,v.column.offset),
     d.outputs.map fun v => (v.label.name,v.position,v.column.offset))

theorem positions :
    labelsOf splitPack = some ([("xs",0,0)],[("part",0,0),("saved",1,0)]) ∧
    labelsOf inRecord = some ([("xs",0,0)],
      [("result.marker",0,0),("result.inner.data",0,8),("result.part",0,24)]) ∧
    labelsOf fromRecord = some ([("p.a.data",0,0),("p.b.data",0,16)],[("rest.data",0,0)]) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

-- Every tuple lists the number of inputs, number of cleanup receipts
-- and the name, backing generation and byte displacement of each result.
theorem twoResults :
    observation splitPack = some (printed ["31","47"],
      [(0,0,[]),(1,1,[("part",1,8),("saved",2,0)])]) := by decide +kernel

theorem twoFields :
    observation inRecord = some (printed ["31","47"],
      [(0,0,[]),(1,1,[("result.inner.data",2,0),("result.part",1,8)])]) := by decide +kernel

theorem equalLeafNames :
    observation fromRecord = some (printed ["31"],[(0,0,[]),(2,0,[("rest.data",1,8)])]) := by
  decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Products.Tests
