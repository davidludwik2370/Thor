import P3GeneralChoice
import P3GeneralExitCases

namespace Production.Standard.General.Choice.Tests
open PartC Control Control.Cases
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

def signed : Domain W where
  test r x y := match r with
    | .eq => x == y | .ne => x != y | .lt => x.slt y | .gt => y.slt x
    | .le => x.sle y | .ge => y.sle x
  bit b := if b then 1 else 0
  read xs := xs == [1]
  boolean b := by cases b <;> decide +kernel

def skipArm (value : W) : Code :=
  writeChoice signed (site 8) (some (mark value))
    [([], .yield [mark 8,mark 9]),
     ([.dynamic .lt (mark 1),.dynamic .ge (mark 2),.dynamic .ne (mark 7)],.keep),
     ([.dynamic .gt (mark 3)],.yield [mark 4,mark 5])]
    [mark 6,mark 7] writePair

def grouping (v : W) : Code :=
  writeChoice signed (site 8) (some (mark v))
    [([.bounds false (mark 3) (mark 5),.exactValue 6],.yield [mark 4,mark 5]),
     ([],.keep)] [mark 1,mark 2] writePair

theorem stores :
    ok (sequence (skipArm 2) (emit 42)) [6,7,2,1,2,42] ∧
    ok (skipArm 0) [6,7,0,1] ∧
    ok (skipArm 1) [6,7,1,1,2,7] ∧
    ok (grouping 1) [1,2,1,3,5] ∧
    ok (grouping 6) [1,2,6,3,5,4,5,14,25] ∧
    ¬ok (grouping 6) [1,2,6,3,5,4,14,5,25] ∧
    ¬ok (grouping 5) [1,2,5,3,5,4,5,14,25] := by decide +kernel

def use (e : Code) : Code := .bind e fun vs => one vs emit
def hi : W := 9223372036854775807

theorem boundaries :
    ok (use (interval signed true false (mark hi) (mark 0) (mark hi))) [hi,0,hi,1] ∧
    ok (use (interval signed false false (mark hi) (mark 0) (mark hi))) [hi,0,hi,0] ∧
    ok (use (interval signed true true (mark 2) (mark 3) (mark 1))) [2,3,1,1] ∧
    ok (use (logic signed true (mark 0) (trap (site 3) "skipped"))) [0,0] ∧
    ok (use (logic signed false (mark 1) (mark 0))) [1,1] ∧
    ok (use (logic signed false (mark 0) (mark 1))) [0,1,1] := by decide +kernel

def colors : List (Row W (Result W)) :=
  [([.span true 0 1],.yield [mark 5]),([.exactValue 2],.yield [mark 6])]

def missing : List (Row W (Result W)) :=
  [([.dynamic .le (mark 2)],.yield [mark 5]),([],.yield [mark 6])]

theorem enumeration :
    admissible signed true true false false (some [0,1,2]) colors ∧
    ¬admissible signed true true false false (some [0,1,2,3]) colors ∧
    ¬admissible signed true true true false (some [0,1,2]) colors ∧
    ¬admissible signed true true false true (some [0,1,2]) colors ∧
    ¬admissible signed true true false false (some [0,1,2]) missing ∧
    admissible signed true true false true (some [0,1,2]) missing ∧
    ¬admissible signed false true false true none missing ∧
    ¬admissible signed true true false true none (missing ++ missing) ∧
    ok (use (choose signed (site 1) (some (mark 2)) colors none)) [2,6,6] ∧
    ok (use (choose signed (site 1) (some (mark 3)) colors none)) [3]
      (.trapped (site 1) "unmatched enum value") := by decide +kernel

theorem arities :
    resultTypes true none [.skipWrite,.outputs [2,3],.never] = some [2,3] ∧
    resultTypes false none [.skipWrite,.outputs [2,3]] = none ∧
    resultTypes false none [.never,.outputs [2],.outputs [3]] = none ∧
    resultTypes false (some [2]) [.never,.never] = some [2] ∧
    resultTypes false none [.outputs ([] : List Nat)] = none ∧
    resultTypes false none [.outputs [2],.outputs [2,3]] = none := by decide +kernel

end Production.Standard.General.Choice.Tests
