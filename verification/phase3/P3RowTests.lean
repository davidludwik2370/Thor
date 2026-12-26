import P3CalibrationCases
import P3PackageCases

namespace Production.Standard.Packages.RowExample
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (prepared ask)
open Tests (substitute)
open Calibration (single store loaded)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def raw := include_str "fixtures/row_contracts/main.thor"

def refusal (text : String) : Option Cause :=
  let i := single text
  if loaded text && (Reference.readFile host i).isNone &&
    (Blocks.recognize host i).isNone && (Calls.recognize host i).isNone then
    rowProbe (store text) host i 1
  else none

theorem refused {text c} (denial : refusal text = some c) {env : Scope.Equipment}
    (more : Source) {act} (member : act ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (prepared text act).command)) :
    Reviewed.standard env more host (ask text act) =
      some ((prepared text act).settings host,.invalid c []) := by
  unfold refusal at denial
  dsimp only at denial
  split at denial <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨load,scalar⟩,block⟩,calls⟩ := ok
  have canon : Reviewed.canonical (prepared text act) = single text := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> rfl
  have same : Physical.effective (ask text act) = store text := by funext q; cases q <;> rfl
  rw [Reviewed.atEntry (Calibration.entry load member ready) more,canon,same]
  simp only [Reviewed.decideSource,scalar,Blocks.extend,block,Calls.extend,calls,
    rowFailure denial,Option.map_some]

def missed := substitute raw "for row in rows { delete(row) }" ""
def missing : Cause := ⟨"check","contract-drain",("/p/main.thor",385,397),
  [("/p/main.thor",419,423)]⟩
def reversed := substitute raw " == 1" " == 0"
def transfer : Cause := ⟨"check","contract-owns",("/p/main.thor",215,268),[]⟩

theorem lost : refusal missed = some missing := by decide +kernel
theorem inverted : refusal reversed = some transfer := by decide +kernel

theorem blocked {t : Tools} {more : Source} {a : Attempt} {act} {text c}
    (found : refusal text = some c)
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : Calls.Tests.supports t text act) :
    ∃ ds : List Notice, ∃ log n, ds.map cause = [c] ∧ OriginalReport (ask text act) ds ∧
      Client.Exit t.processor a (ask text act) (.refused ds) log n ∧ Client.Refused log n :=
  Calibration.reportAt (refused found (env := t.equipment) more member ready)
    correct platform fair member

end Production.Standard.Packages.RowExample
