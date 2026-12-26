import P3GeneralMixedChoiceControls
import P3GeneralMixedParentSelection
import P3GeneralMixedJoinedSource
namespace Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open General.Reference.ClosedTests (api requested)

-- The helper consumes a distinct slice and reads the view in the
-- same call. The call conflicts with either parent of the view,
-- including the unselected one, even at its last use.
def inspecting := fieldChange alternatives "main :: proc()" "@(contract={.consume(xs), .read(ys)})\ndispose :: proc(xs: []int, ys: []int) { fmt.println(ys[0]); delete(xs) }\n\nmain :: proc()"
def separateOwner := fieldChange (fieldChange inspecting "a := make" "c := make([]int, 2); a := make")
  "fmt.println(r[0])" "dispose(c, r)"
def competing := fieldChange (fieldChange inspecting "delete(a)" "")
  "fmt.println(r[0])" "dispose(a, r)"
def conflicting := fieldChange (fieldChange inspecting "delete(b)" "")
  "fmt.println(r[0])" "dispose(b, r)"
def laterChoice := fieldChange (fieldChange combinedFlags
  "inserted := push(&rows, a)\n    if !dispose_if(b, inserted) { fmt.println(b[0]); delete(b) }"
  "if !dispose_if(b, true) { fmt.println(b[0]); delete(b) }\n    inserted := push(&rows, a)")
  "if !inserted { delete(a) }" "if !inserted { fmt.println(a[0]); delete(a) }"

theorem competingOwners :
    answers separateOwner = some [(printed ["31","47"],0)] ∧
    observedOrigins separateOwner = some [[(2,8),(2,16),(3,0),(3,8)]] ∧
    refused competing ∧ refused conflicting := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

-- A forced true result must not collapse allocation choices after
-- the join. Ignore duplicate paths when comparing observations.
theorem subsequentChoice :
    observedFlags laterChoice = some (List.replicate 4 [(1,true)]) ∧
    ((answers laterChoice).map List.eraseDups) = some [(printed ["16"],0),(printed [],0)] := by
  constructor <;> decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
