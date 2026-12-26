import P3GeneralLoanVisits
import P3GeneralTraceRoundTrip
import P3GeneralContractLimits

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Loans.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
open Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 210000000

def insert (pre : String) := fieldChange ct_exclusive "fmt.println(at(b))" (pre ++ "\n    fmt.println(at(b))")

theorem repeated : (examine (insert "fmt.println(at(b))")).map accepted = some true := by
  decide +kernel

theorem competingOwner :
    contractIssue (insert "fmt.println(a[0])") = some "contract-exclusive" ∧
    contractIssue (insert "fmt.println(at(a))") = some "contract-exclusive" ∧
    (examine (insert "fmt.println(a[0])")).isNone ∧
    (examine (insert "fmt.println(at(a))")).isNone := by
  decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Replay.Loans.Tests
