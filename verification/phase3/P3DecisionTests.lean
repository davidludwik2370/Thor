import P3DecisionProofs
import P3PlaceDelivery

namespace Production.Standard.Packages.Decisions
open PartC Flow
open Tests (substitute)
open Calibration (visit trial)
open Reviewed.OrdinaryTests (Setup Result fromTrial fromBytes refused)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 95000000

def raw := include_str "fixtures/decisions/main.thor"
def lines (xs : List Int) := xs.map (fun i => Blocks.newline (BitVec.ofInt 64 i))
def output := lines [0,3,2,7,22,7,22,1,0,1,1,23,22,23,22,-1,0,9,6,42,42,12,13]

theorem ok : trial raw 240 1600 = some output := by decide +kernel

-- The dynamic switch is executed twice in two worlds. Only the
-- explicit host occurrence contributes a value to the stage table.
def hostRecords (text : String) : Option Stage.Values := do
  let graph ← visit text
  let w ← Stage.replay 100 (Stage.schedule graph.code)
  return w.values

example : hostRecords raw = some [(("main","/p/main.thor",862,878),.number 12)] :=
  by decide +kernel

variable {t : Tools} {more : Source} {a ab ar : Attempt}

theorem delivered (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar raw) : Result t a ab ar raw output :=
  fromTrial ok correct setup

def locked := substitute raw "x := 7" "x :> 7"
def frozen (i : Nat) : Cause :=
  ⟨"check","binding-immutable",("/p/main.thor",i,i+1),[("/p/main.thor",287,288)]⟩

-- One original destination per assignment, independent of the number
-- of writes in its possible paths. Even a skipped arm does not exempt
-- the other arms from checking.
theorem violations : Calibration.diagnoses locked = some [frozen 312, frozen 549] :=
  by decide +kernel

theorem denied (correct : Correct (Reviewed.standard t.equipment more) t)
    (setup : Setup t a ab ar locked) :
    refused t a ab ar locked [frozen 312, frozen 549] := by
  obtain ⟨g,hit,errors⟩ := Option.map_eq_some_iff.mp violations
  have rejected := Calibration.first (env := t.equipment) more (act := .vet)
    (by simp) setup.vet hit
  simp only [Program.plan,errors,resolve,Option.map] at rejected
  have seen : Calibration.loaded locked := by decide +kernel
  exact fromBytes correct setup seen rejected

end Production.Standard.Packages.Decisions
