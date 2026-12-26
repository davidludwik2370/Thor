import P3Stops
import P3PlaceProofs
import P3PackageCases

/- Read the actual fixture bytes. Each trial includes dispatch through
   the ordinary reference readers, instance closure, checks, staging and
   startup. The finite counts are witnesses, never semantic cutoffs. -/
namespace Production.Standard.Packages.Callbacks
open PartC Flow
open Calibration (trial visit)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000

def raw := include_str "fixtures/callbacks/main.thor"
def heap := include_str "fixtures/callbackresults/main.thor"
def action := include_str "fixtures/callbackvoid/main.thor"
def bad := include_str "fixtures/callbackbad.thor"
def absent := include_str "fixtures/callbacknil.thor"
def out := ([5,16,4,49,8,9] : List Nat).map (fun n => Blocks.newline (BitVec.ofNat 64 n))

-- A reassigned cell, an earlier copy, a nil fallback, a demanded
-- specialization and one argument with a visible effect, in that order.
theorem execution : trial raw 150 400 = some out := by decide +kernel
theorem transfer : trial heap 90 260 = some [Blocks.newline 42] := by decide +kernel
theorem void : trial action 60 100 = some [Blocks.newline 7] := by decide +kernel

def issue (lo hi : Nat) : Cause := ⟨"check","fn-callback",("/p/main.thor",lo,hi),[]⟩

theorem blocked : Calibration.diagnoses bad = some [issue 230 238] := by decide +kernel

def erased := Tests.substitute bad "f: Callback = twice\n    f = ordinary"
    "erased: proc(int) -> int = twice\n    f: Callback = erased"
example : Calibration.diagnoses erased = some [issue 253 259] := by decide +kernel
example : Calibration.diagnoses (Tests.substitute bad "= twice\n    f = ordinary" "= ordinary") =
    some [issue 216 224] := by decide +kernel
example : Calibration.diagnoses (Tests.substitute
    (Tests.substitute bad "    f: Callback = twice\n    f = ordinary\n" "") "4, f" "4, ordinary") =
    some [issue 214 222] := by decide +kernel

def trapped (s : String) : Option Site := do
  let report ← Stops.completed s 60 120
  let .trapped p "Cannot call a nil fn callback" := report.result | none
  guard (report.output.isEmpty && report.shared.owners.isEmpty)
  return p

example : trapped absent = some ("/p/main.thor",87,96) := by decide +kernel

end Production.Standard.Packages.Callbacks
