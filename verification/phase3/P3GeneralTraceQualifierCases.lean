import P3GeneralTraceRoundTrip
import P3GeneralContractLimits

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
set_option autoImplicit false

open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

def lockedOne : Files := [("main.thor", include_str "fixtures/contract-surface-locked-argument/main.thor")]
def lockedTwo : Files := [("main.thor", include_str "fixtures/contract-surface-locked-pair/main.thor")]

def readArguments (fs : Files) : Option (List (List Nat)) := do
  let r ← examine fs
  return ← r.frames.mapM fun s => s.frame.inputs.mapM fun x => do
    guard (x.path.allocation.owner.isNone && !x.path.allocation.mutable)
    return x.path.allocation.base.generation

theorem readonly : digest lockedOne = some (printed ["23"],2,2,3) ∧
    digest lockedTwo = some (printed ["true","false","false"],4,4,10) := by decide +kernel

-- The argument scratch cell cannot collapse the two entries, omit
-- a repeated operand or reverse them in the observed invocation.
def ordered : Option Bool := do
  let [[],[a,b],[c,d],[e,f]] ← readArguments lockedTwo | none
  return (a != b && a == d && b == c && a == e && e == f)

theorem actuals : ordered = some true := by decide +kernel

theorem noWrites :
    (examine (fieldChange lockedOne "return alias[0]" "alias[0] = 4; return alias[0]")).isNone ∧
    (examine (fieldChange lockedTwo "return left" "right[0] = 1; return left")).isNone ∧
    (examine (fieldChange lockedOne "return alias[0]" "delete(alias); return 3")).isNone := by
  decide +kernel


-- Isolate the contract projection from any earlier refusal in the
-- surface type checker. Read two operands through one scratch slot.
def staticCopies : Option Bool := do
  let request := input lockedTwo .build
  let raw ← General.Reference.Surface.table host request
  let headers ← General.Reference.Surface.callingConvention host.host raw
  let bodies ← General.Reference.Surface.files headers
  let env ← General.Reference.Surface.Ownership.link headers bodies
  let (_,main) ← env.find? (fun row => row.2.func.head.symbol == "main")
  let one : Site := ("test.thor",1,2)
  let two : Site := ("test.thor",5,6)
  let take := fun (p : Site) (s : Contracts.Frame) => do
    let ops ← General.Reference.Surface.Ownership.afterArgs p .protect 1 []
    ops.foldlM (fun state op => (Contracts.simple main state op).toOption)
      (s.push (Contracts.owner p))
  let left ← take one {}
  let both ← take two left
  let [.header b,.header a] := both.stack | none
  return a.roots == [one] && b.roots == [two] &&
    !a.whole && !b.whole && !a.writable && !b.writable &&
    a.loan == some one && b.loan == some two &&
    (Contracts.mayWrite main a one).toOption.isNone &&
    (Contracts.mayWrite main b two).toOption.isNone &&
    (both.retire main one a).toOption.isNone &&
    (both.retire main two b).toOption.isNone

theorem noAuthority : staticCopies = some true := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
