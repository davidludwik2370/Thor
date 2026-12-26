import P3QueryProofs
import P3CalibrationCases
import P3PackageCases

namespace Production.Standard.Packages.Query.Tests
open PartC Flow Calibration
open RequestTests (host)
open Reviewed.Tests (ask prepared)
open Production.Standard.Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 54000
set_option maxHeartbeats 45000000

def raw := include_str "fixtures/query/main.thor"
def changed := substitute raw "choose(mark(91), mark(92))"
def mixed := changed "choose(mark(91), false)"
def direct := changed "mark(false)"
def short := changed "choose(mark(91))"
def noResult := changed "put()" ++ "\nput :: proc() { fmt.println(90) }\n"
def bad (lo hi : Nat) := cause ("/p/main.thor",lo,hi)
def out := ([7,1,2,93,3] : List Nat).map fun v => Blocks.newline (BitVec.ofNat 64 v)

def issue (text : String) : Option Cause :=
  let i := single text
  if loaded text && (Reference.readFile host i).isNone &&
    (Blocks.recognize host i).isNone && (Calls.recognize host i).isNone then
    problemAt (store text) host i 1
  else none

theorem diagnosed {env : Scope.Equipment} {text reason} (err : issue text = some reason)
    (more : Source) {act} (member : act ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (prepared text act).command)) :
    Reviewed.standard env more host (ask text act) =
      some ((prepared text act).settings host,.invalid reason []) := by
  unfold issue at err
  dsimp only at err
  split at err <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨load,scalar⟩,block⟩,calls⟩ := ok
  have canon : Reviewed.canonical (prepared text act) = single text := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> rfl
  have same : Physical.effective (ask text act) = store text := by funext q; cases q <;> rfl
  rw [Reviewed.atEntry (entry load member ready) more,canon,same]
  simp only [Reviewed.decideSource,scalar,Blocks.extend,block,Calls.extend,calls,
    selected err,Option.map_some]

-- The query precedes the type and both declarations it uses. The later
-- evaluated call runs left to right, including its own side effects.
theorem printed : trial raw 150 400 = some out := by decide +kernel

def result (text : String) : Option String := do
  let g ← visit text
  g.runtime.abi.reflection.lookup "Selected"

example : result raw = some "int" := by decide +kernel
example : issue raw = none := by decide +kernel
theorem wrongType : issue mixed = some (bad 107 112) := by decide +kernel
theorem concreteType : issue direct = some (bad 95 100) := by decide +kernel
theorem wrongArity : issue short = some (bad 72 107) := by decide +kernel
theorem empty : issue noResult = some (bad 72 96) := by decide +kernel

-- Changing a qualifier without changing the import is not a recognized
-- intrinsic. An unresolved name cannot justify inventing a call error.
def missing := substitute raw "ti.result_type_of" "absent.result_type_of"
example : (visit missing).isNone && (issue missing).isNone := by decide +kernel
example : issue (changed "unknown(mark(1))") = none := by decide +kernel
example : issue (changed "mark(unknown(1))") = none := by decide +kernel
example : (visit (changed "choose(mark(91), false)")).isNone := by decide +kernel

-- Namespace and type dependencies are real inputs to the computation.
def renamed := substitute (substitute raw "import ti " "import ") "ti." "intrinsics."
def cycle := substitute raw "Amount :: int" "Amount :: Selected"
def constrained := substitute raw "-> T {" "-> T where T in [int] {"
example : result renamed = some "int" := by decide +kernel
example : (visit cycle).isNone && (issue cycle).isNone := by decide +kernel
example : result constrained = some "int" := by decide +kernel

-- Probe the type round itself. A later use of the alias as an integer
-- must not be the reason for rejecting this incompatible witness.
def selectedType (text : String) : Option Calls.Ty := do
  let file ← page (context host (single text)) ⟨"/p","main.thor",ThorInput.word text⟩
  let ds ← declarations [file] []
  let defs := ds.filter (!·.decl.callable)
  let types ← resolveTypes ds defs.length {} defs
  types.names.lookup "Selected"
def boolCall (text : String) :=
  substitute (substitute text "return x+y" "return x") "choose(mark(91), mark(92))" "choose(true, false)"
example : selectedType (boolCall raw) = some .bool := by decide +kernel
example : selectedType (boolCall constrained) = none := by decide +kernel
example : selectedType noResult = none := by decide +kernel
example : selectedType mixed = none := by decide +kernel

end Production.Standard.Packages.Query.Tests
