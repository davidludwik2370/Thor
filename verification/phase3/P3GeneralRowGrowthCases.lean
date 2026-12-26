import P3GeneralRowAllocated
import P3GeneralRowRepeatedCalls

namespace Production.Standard.General.History.Origins.Storage.Growth.Tests
open PartC Packages.RowResults Source.Tests
open Packages.Calibration (single store)
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 180000000
set_option synthInstance.maxSize 2048

def counts (text : String) : Option (List Nat) := do
  let (_,all) ← replayFiles (store text) host (single text) 1 10 250
  return all.map fun path => path.installations.length

theorem mixed : counts demo = some [0,1] ∧ counts saved = some [0,1,2] ∧
    counts two = some [0,1,1,2] := by decide +kernel

theorem allLengths : counts many = some [0,1,2,3,4,5,6,7,8,8,9] := by decide +kernel

end Production.Standard.General.History.Origins.Storage.Growth.Tests
