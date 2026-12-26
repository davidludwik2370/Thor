import P3DefaultProofs
import P3PackageCases
import P3PlaceProofs

namespace Production.Standard.Packages.Defaults
open PartC Calls Flow
open Calibration (trial visit diagnoses)
set_option autoImplicit false
set_option maxRecDepth 55000
set_option maxHeartbeats 55000000

def raw := include_str "fixtures/defaults/main.thor"
def overrideOnly := include_str "fixtures/overridden/main.thor"
def capture := Tests.substitute overrideOnly "x + 1 < y" "x && b"
def issue : Cause := ⟨"check","call-default",("/p/main.thor",101,102),[]⟩
def out := ([7,3,3,6,9] : List Nat).map (fun n => Blocks.newline (BitVec.ofNat 64 n))

theorem choose : trial raw 150 400 = some out := by decide +kernel
theorem skip : trial overrideOnly 90 250 = some [Blocks.newline 11] := by decide +kernel
theorem blocked : diagnoses capture = some [issue] := by decide +kernel

-- There is exactly one helper instance when needed. It is not a
-- callable public API. A complete override never requests its body.
def inventory (text : String) : Option (List String × Bool) := do
  let g ← visit text
  let nested := g.code.filter (fun (_,f) => privateDefault f.head.symbol)
  let publicKeys := g.runtime.abi.signatures.map Prod.fst
  return (nested.map Prod.fst,publicKeys.any privateDefault)

example : inventory raw = some ([instanceKey (defaultKey "choose") [.int,.int]],false) :=
  by decide +kernel
example : inventory overrideOnly = some ([],false) := by decide +kernel

end Production.Standard.Packages.Defaults
