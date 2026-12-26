import P3GeneralMixedCases
import P3GeneralMixedFacts
namespace Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def dropCleanup (fs : Files) := fieldChange fs "defer delete(rows)" ""
def broken (fs : Files) := fieldChange fs "if push(&rows, a)" "if !push(&rows, a)"
def afterDrain := fieldChange tableCase "clear_rows(rows)" "clear_rows(rows); fmt.println(first(a))"
def earlyDelete := fieldChange src "row := rows[0]" "row := rows[0]; delete(a)"
def badSlot := fieldChange src "row := rows[0]" "row := rows[1]"
def sameDest := fieldChange pair "a, &y)" "a, &x)"
def sameSource := fieldChange pair "&x, b, a" "&x, a, a"
def usedAfter := fieldChange pair "swap_first(x, y)" "swap_first(a, y)"
def missingDelete := fieldChange pair "defer delete(y)" ""

def openCharges (fs : Files) : Option (List (Nat × Nat)) := do
  let rs ← review host (input fs .build) 400
  return rs.map fun r =>
    (r.outstanding.length,(r.outstanding.map Pure.Debt.generation).eraseDups.length)

-- A list allocated only on success is not a debt on refusal.
-- Two different local names for a moved buffer owe only one release.
theorem debts :
    openCharges (dropCleanup src) = some [(0,0),(1,1)] ∧
    openCharges missingDelete = some [(2,1)] := by decide +kernel

theorem unusable :
    (answers afterDrain).isNone ∧ (answers (broken src)).isNone ∧
    (answers earlyDelete).isNone ∧ (answers badSlot).isNone ∧
    (answers sameDest).isNone ∧ (answers sameSource).isNone ∧
    (answers usedAfter).isNone := by decide +kernel

-- Make the last branch invalid while leaving the first unchanged.
-- Our all-plan certificate must refuse a partial execution.
def lastOnly : Option Bool := do
  let program ← Mixed.read host (input src .build)
  let [first,last] := program.plans | none
  let bad : Plan := {last with code := last.code ++ [.release ("unknown",0,0) ("unknown",0,0)]}
  let changed := {program with plans := [first,bad]}
  return (attempt changed 400 first).isSome &&
    (attempt changed 400 bad).isNone && (report changed 400).isNone

theorem allRequired : lastOnly = some true ∧
    (answers src 12).isNone ∧ (answers src 0).isNone := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
