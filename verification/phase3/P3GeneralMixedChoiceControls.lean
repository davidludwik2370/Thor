import P3GeneralMixedChoiceCases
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
def moveRelease (fs : Files) (name point : String) :=
  let released := "delete(" ++ name ++ ")"
  fieldChange (fieldChange fs released "") point (released ++ "; " ++ point)

def inverted := fieldChange (fieldChange (fieldChange (fieldChange (fieldChange
    (fieldChange (fieldChange guards "if ok" "if !failed") "ok: bool" "failed: bool")
    "return false" "return REPLACE") "return true" "return false")
    "return REPLACE" "return true") "if !x" "if x") "if !y" "if y"

def bothFalse := fieldChange guards "dispose_if(b, true)" "dispose_if(b, x)"
def sameActual := fieldChange alternatives "pick(a, false, b)" "pick(a, false, a)"
def afterLast := moveRelease alternatives "a" "delete(b)"
def wrongBefore := moveRelease alternatives "a" "fmt.println(r[0])"
def wrongBefore2 := moveRelease alternatives "b" "fmt.println(l[0])"
def badGuard := fieldChange guards "if !x" "if !y"
def changedNames := fieldChange guards "if ok" "if other"
def wrongConsume := fieldChange guards "delete(xs); return true" "delete(xs); return false"
def alsoTaken := fieldChange guards ".consume(xs)" ".take(xs)"
def wrongInput := fieldChange alternatives "return_view(left, right)" "return_view(left)"
def rebound := fieldChange guards "y :=" "x :="
def readLost := fieldChange guards "if !y" "fmt.println(b[0]); if !y"
def repeatedView := fieldChange alternatives "return_view(left, right)" "return_view(left, left)"
def lateDefer := fieldChange guards "if !x" "defer delete(b); if !x"
def mixedKinds := fieldChange alternatives "pick(a, false, b)" "pick(a, b, false)"
def wrongWhen := fieldChange combinedFlags "if !inserted" "if inserted"

-- A repeated actual in distinct argument positions has one lifetime.
-- Repeating the same formal in a promise is a different situation.
theorem commonSource :
    observedOrigins sameActual = some [[(1,8),(1,16),(1,0),(1,8)]] ∧
    answers sameActual = some [(printed ["31","0"],0)] ∧
    answers afterLast = some [(printed ["31","47"],0)] := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem complement :
    observedFlags inverted = some (List.replicate 4 [(1,true),(4,false)]) ∧
    answers inverted = some (List.replicate 4 (printed ["16"],0)) ∧
    observedFlags bothFalse = some (List.replicate 4 [(1,false),(4,false)]) ∧
    answers bothFalse = some (List.replicate 4 (printed ["28","16"],0)) ∧
    answers alsoTaken = some (List.replicate 4 (printed ["16"],0)) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

-- Failing to derive a schedule is a limit of the source reader.
-- It does not by itself classify a program as unsafe.
def refused (fs : Files) := (Mixed.read host (input fs .build)).isNone

theorem otherParents :
    refused wrongBefore ∧ refused wrongBefore2 ∧ refused wrongInput ∧
    refused repeatedView ∧ refused mixedKinds := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem guardDisagreements :
    refused badGuard ∧ refused changedNames ∧ refused wrongConsume ∧
    refused rebound ∧ refused readLost ∧ refused lateDefer ∧ refused wrongWhen := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
