import P3DecisionTests

namespace Production.Standard.Packages.Decisions
open PartC Flow
open Tests (substitute)
open Calibration (trial visit)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 95000000

-- Failure to derive a program is deliberately weaker than a
-- source rejection theorem. None may silently execute another arm.
example : (visit (substitute raw "case 3, 4: mark(x), mark(row[0])" "case 3: mark(8)")).isNone :=
  by decide +kernel
example : (visit (substitute raw "case: 14" "case: break")).isNone := by decide +kernel
example : (visit (substitute raw "    case: 14\n" "")).isNone := by decide +kernel
example : (visit (substitute raw "case 0: break" "case true: break")).isNone := by decide +kernel

-- Dynamic suppression is different from host scheduling. A selected
-- bad address stops before the other result or any store. When the
-- label misses, even its index computation is absent.
def dormant := substitute raw "mark(50)" "row[mark(3)]"
def fault := substitute dormant "switch mark(3)" "switch mark(1)"
example : trial dormant 240 1600 = some output := by decide +kernel
theorem abort : Stops.trap fault 240 1600 =
    some (lines [0,1,2,3], ("/p/main.thor",353,365), 1) := by decide +kernel

def hosted := substitute raw "mark(50)" "#run classify(2)"
example : hostRecords hosted = some [(("main","/p/main.thor",353,369),.number 12),
    (("main","/p/main.thor",870,886),.number 12)] := by decide +kernel
example : trial hosted 240 1600 = some output := by decide +kernel

-- Equal endpoints are nonempty only under the closed convention.
-- The upper endpoint can be the maximum signed machine integer.
open Calls.Decision (truth)
example : truth false 3 3 3 = false := by decide +kernel
example : truth true 3 3 3 = true := by decide +kernel
example : truth true 0x7fffffffffffffff 0x8000000000000000 0x7fffffffffffffff = true :=
  by decide +kernel
example : truth false 0x7fffffffffffffff 0x8000000000000000 0x7fffffffffffffff = false :=
  by decide +kernel

end Production.Standard.Packages.Decisions
