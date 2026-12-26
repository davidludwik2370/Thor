import P3RelayProofs
import P3ContractTests
import P3OwnerCases

namespace Production.Standard.Packages.ContractExample.Relay
open Calibration (trial visit)
open Tests (substitute)
open Owned (fault)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def chain := include_str "fixtures/contract_relay/main.thor"
def after := substitute chain "drop(moved)"

theorem sameOutput : trial chain 120 500 = trial raw 120 500 := by
  rw [ok]
  decide +kernel
example : fault (after "") = some ("contract-return-owned",(815,824),[]) := by decide +kernel
example : fault (after "drop(moved)\n    fmt.println(part[0])") =
    some ("contract-check",(857,861),[(815,824)]) := by decide +kernel
example : fault (after "drop(moved[:])") =
    some ("contract-check",(829,843),[]) := by decide +kernel
example : fault (substitute chain "pass(row)" "pass(row[:])") =
    some ("contract-check",(815,827),[]) := by decide +kernel

-- Neither a circular dependency nor an argument computation is a
-- permutation of arguments backed by a previously available promise.
example : (visit (substitute chain "return forward(item)" "return pass(item)")).isNone :=
  by decide +kernel
example : (visit (substitute chain "return send(y)" "return send(y[:])")).isNone :=
  by decide +kernel

def guarded := include_str "fixtures/contract_relay_guard/main.thor"
example : trial guarded 120 500 = some [Blocks.newline 3] := by decide +kernel
example : trial (substitute guarded "pass(false, a)" "pass(true, a)") 120 500 =
    some [Blocks.newline 3] := by decide +kernel
example : fault (substitute guarded "if !ok" "if ok") =
    some ("contract-check",(338,339),[(307,321)]) := by decide +kernel

def multi := include_str "fixtures/contract_relay_choice/main.thor"
def later := substitute multi "    fmt.println(part[0])\n    step(b)"
  "    step(b)\n    fmt.println(part[0])"
example : trial multi 120 500 = some [Blocks.newline 0, Blocks.newline 1] := by decide +kernel
example : fault later = some ("contract-exclusive",(461,465),[]) := by decide +kernel
-- A forwarded summary keeps the two sources. Even the known true
-- case still needs a precision improvement beyond a direct selector.
example : fault (substitute later "len(a) > len(b)" "true") =
    some ("contract-exclusive",(450,454),[]) := by decide +kernel
example : fault (substitute later "len(a) > len(b)" "false") =
    some ("contract-exclusive",(451,455),[]) := by decide +kernel
example : (visit (substitute multi "return choose(y, x, b)" "return choose(y, y, b)")).isNone :=
  by decide +kernel

end Production.Standard.Packages.ContractExample.Relay
