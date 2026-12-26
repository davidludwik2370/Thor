import P3GeneralRowFromFiles
import P3GeneralRowLedgerCases

namespace Production.Standard.General.History.Origins.Storage.Tests
open PartC Packages.RowResults
open Packages.Calibration (single store)
open RequestTests (host)
open Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 2048

def installedSizes (text : String) : Option (List (List Nat)) := do
  let paths ← fromFiles (store text) host (single text) 1 100
  return paths.map fun branch => branch.installations.map fun row => row.2.size

theorem distinct :
    installedSizes demo = some [[],[8]] ∧
    installedSizes saved = some [[],[16],[8,16]] := by decide +kernel

end Production.Standard.General.History.Origins.Storage.Tests
