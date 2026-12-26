import P3DecisionTests

namespace Production.Standard.Packages.Decisions
open PartC Flow
open Tests (substitute)
open Calibration (trial visit)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 95000000

def predicate := substitute (substitute raw "switch mark(i)" "switch")
  "case 0: break" "case mark(i) == 0: break"
example : trial predicate 240 1600 = some output := by decide +kernel

-- A default written before cases is still the last resort. A
-- statement switch may have no default, even in the same block.
def insert (s : String) := substitute raw "    y :>" (s ++ "    y :>")
def statements := insert (
  "    switch mark(2) {\n    case: fmt.println(90)\n" ++
  "    case < mark(1), 2: fmt.println(92)\n    case > mark(0): fmt.println(91)\n    }\n" ++
  "    switch {\n    case x < 2: fmt.println(44)\n    case x > 8: fmt.println(x)\n    }\n")
example : trial statements 240 1600 =
    some (lines [0,3,2,7,22,7,22,1,0,1,1,23,22,23,22,2,1,92,23,-1,0,9,6,42,42,12,13]) :=
  by decide +kernel
def single := insert (
  "    x = switch {\n    case mark(x) < 4: mark(0)\n    case: break\n    }\n    fmt.println(x)\n")
example : trial single 240 1600 =
    some (lines [0,3,2,7,22,7,22,1,0,1,1,23,22,23,22,23,23,-1,0,9,6,42,42,12,13]) :=
  by decide +kernel

-- Match colons at the same nesting level, even with line breaks.
def nested := substitute (substitute raw "mark(-1) in mark(0)..<mark(9)" "mark(6) in mark(0)..=mark(6)")
  "? mark(40)" "? mark(7) > 6 ? mark(40) : mark(45)"
example : trial nested 240 1600 =
    some (lines [0,3,2,7,22,7,22,1,0,1,1,23,22,23,22,6,0,6,7,40,40,12,13]) := by decide +kernel
example : trial (substitute raw "mark(40)\n" "mark(40) // live?\n") 240 1600 = some output :=
  by decide +kernel
example : trial (substitute raw "..<mark(9)" "..mark(9)") 240 1600 = some output :=
  by decide +kernel

end Production.Standard.Packages.Decisions
