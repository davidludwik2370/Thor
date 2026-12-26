import P3GeneralBoundsMode
import P3GeneralPackCases
import P3GeneralFieldCases
import P3GeneralReplayChecks

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
set_option autoImplicit false
set_option maxRecDepth 160000
set_option maxHeartbeats 220000000

-- A monomorphic sibling uses the same package and body. Its generic
-- original is checked against both readers in P3GeneralSpecializedBounds.
def switchedBounds (caller callee : String) : Files :=
  let change := fun (t mode : String) => Packages.Tests.substitute t "package main" ("package main" ++ mode)
  [("helper.thor",change (Packages.Tests.substitute (include_str "fixtures/migrated/helper.thor")
      "$T" "int") callee),
   ("main.thor",change (Packages.Tests.substitute (include_str "fixtures/migrated/main.thor")
      " /*odin-bounds*/" "") caller)]

def markerText := " /*odin-bounds*/"

theorem migratedCaller :
    Obligations (switchedBounds markerText "") (printed ["42"]) := by
  apply fromFiles (n := 4000) <;> decide +kernel

def justBounds (fs : Files) (p : Site) :=
  (Compare.fresh fs).any fun r => r.output.isEmpty && decide (r.result = .trapped p "bounds")

theorem migratedHelper :
    justBounds (switchedBounds "" markerText) ("/p/helper.thor",74,79) ∧
    justBounds (switchedBounds "" "\t/*odin-bounds*/") ("/p/helper.thor",74,79) ∧
    Compare.fresh (switchedBounds markerText "\n/*odin-bounds*/") = some (printed ["42"]) ∧
    Compare.fresh (switchedBounds markerText " /*odin-bounds */") = some (printed ["42"]) := by
  decide +kernel

def onMarked (text : String) : Files := [("main.thor",text)]
def ordinaryBounds (text : String) := fieldChange (onMarked text) markerText ""

def migrated_slice := "package main /*odin-bounds*/\nimport \"core:fmt\"\n\nmain :: proc() {\n    row ~:= make([]int,3)\n    row[2]=42\n    i:=-1\n    fmt.println(row[i])\n}\n"
def migrated_fixed := "package main /*odin-bounds*/\nimport \"core:fmt\"\n\nmain :: proc() {\n    row:=[3]int{1,2,3}\n    i:=-1\n    fmt.println(row[i])\n}\n"
def migrated_const := "package main /*odin-bounds*/\nimport \"core:fmt\"\n\nmain :: proc() {\n    row:=[3]int{1,2,3}\n    fmt.println(row[-1])\n}\n"
def migrated_frozen := "package main /*odin-bounds*/\nimport \"core:fmt\"\n\nmain :: proc() {\n    row:>[3]int{1,2,3}\n    i:=-1\n    fmt.println(row[i])\n}\n"
def migrated_view := "package main /*odin-bounds*/\nimport \"core:fmt\"\n\nmain :: proc() {\n    row ~:= make([]int,3)\n    i:=-1\n    fmt.println(len(row[i:]))\n}\n"
def migrated_write := "package main /*odin-bounds*/\nimport \"core:fmt\"\n\nmain :: proc() {\n    row ~:= make([]int,3)\n    i:=-1\n    row[i]=7\n    fmt.println(row[2])\n}\n"

theorem migratedPlaces :
    justBounds (onMarked migrated_slice) ("/p/main.thor",131,137) ∧
    justBounds (onMarked migrated_fixed) ("/p/main.thor",114,120) ∧
    justBounds (onMarked migrated_frozen) ("/p/main.thor",114,120) ∧
    justBounds (onMarked migrated_view) ("/p/main.thor",121,128) ∧
    justBounds (onMarked migrated_write) ("/p/main.thor",105,111) := by
  decide +kernel

theorem relativePlaces :
    Compare.fresh (ordinaryBounds migrated_slice) = some (printed ["42"]) ∧
    Compare.fresh (ordinaryBounds migrated_fixed) = some (printed ["3"]) ∧
    Compare.fresh (ordinaryBounds migrated_frozen) = some (printed ["3"]) ∧
    Compare.fresh (ordinaryBounds migrated_view) = some (printed ["1"]) ∧
    Compare.fresh (ordinaryBounds migrated_write) = some (printed ["7"]) := by
  decide +kernel

def endpointEdit (item : String) := fieldChange (onMarked migrated_slice)
    "i:=-1\n    fmt.println(row[i])" ("fmt.println(" ++ item ++ ")")

-- Failure to construct is only a missing positive reading.
theorem noStaticAccess :
    (openMain (onMarked migrated_const)).isSome = false ∧
    ["row[-1]", "row[int(-1)]", "row[1-2]", "len(row[-1:])", "len(row[:-1])",
      "len(row[1:0])", "len(row[2:1])"].all (fun s => (openMain (endpointEdit s)).isNone) ∧
    Compare.fresh (endpointEdit "row[2]") = some (printed ["42"]) ∧
    Compare.fresh (endpointEdit "len(row[1:1])") = some (printed ["0"]) := by
  decide +kernel

-- Keep this discrepancy observable. A common trap and trace do not
-- establish equivalence of the two live heaps.
def reverseView := onMarked "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    row ~:= make([]int,3)\n    row[2]=42\n    fmt.println(len(row[-1:-2]))\n}\n"

def trapDisagreement (fs : Files) : Bool :=
  match Compare.priorReplay fs,Compare.fresh fs with
  | some a,some b => decide (a.output = b.output ∧ a.result = b.result ∧
      a.result = .trapped ("/p/main.thor",109,119) "bounds" ∧ a.shared ≠ b.shared)
  | _,_ => false

theorem reverseStillOpen :
    trapDisagreement reverseView ∧
    Compare.same (Compare.priorReplay reverseView) (Compare.fresh reverseView) = false := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
