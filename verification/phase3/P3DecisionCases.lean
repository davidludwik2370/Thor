import P3DecisionTests

namespace Production.Standard.Packages.Decisions
open PartC Flow
open Tests (substitute)
open Calibration (trial visit)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 95000000

-- Parentheses preserve whole-assignment skip semantics. Destinations
-- still run, while the false labels and the skipped RHS have no stores.
def skipped := substitute (substitute (substitute raw
  "switch mark(3)" "(switch mark(2)") "case >= mark(1):" "case >= mark(3):")
    "}\n    fmt.println(row[0])" "})\n    fmt.println(row[0])"
example : trial skipped 240 1600 =
    some (lines [0,2,2,3,22,7,1,0,1,1,8,7,8,7,-1,0,9,6,42,42,12,13]) := by decide +kernel

-- Overlap selects the earliest true predicate. Only reachable label
-- effects appear, including under disjunction and dynamic intervals.
def key (x : String) := substitute raw "switch mark(3)" ("switch mark(" ++ x ++ ")")
def labels (xs : String) := substitute raw "case 3, 4:" ("case " ++ xs ++ ":")
example : trial (key "1") 240 1600 =
    some (lines [0,1,2,50,51,50,51,1,0,1,1,52,51,52,51,-1,0,9,6,42,42,12,13]) := by decide +kernel
example : trial (key "8") 240 1600 =
    some (lines [0,8,2,1,52,53,52,53,1,0,1,1,54,53,54,53,-1,0,9,6,42,42,12,13]) := by decide +kernel
example : trial (labels "mark(3), mark(4)") 240 1600 =
    some (lines [0,3,2,3,7,22,7,22,1,0,1,1,23,22,23,22,-1,0,9,6,42,42,12,13]) := by decide +kernel
example : trial (labels "mark(2), mark(3)") 240 1600 =
    some (lines [0,3,2,2,3,7,22,7,22,1,0,1,1,23,22,23,22,-1,0,9,6,42,42,12,13]) := by decide +kernel
example : trial (labels "mark(1)..=mark(3)") 240 1600 =
    some (lines [0,3,2,1,3,7,22,7,22,1,0,1,1,23,22,23,22,-1,0,9,6,42,42,12,13]) := by decide +kernel

end Production.Standard.Packages.Decisions
