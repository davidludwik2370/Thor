import P3ContractTests
import P3OwnerCases

namespace Production.Standard.Packages.ContractExample
open Calibration (trial visit)
open Tests (substitute)
open Owned (fault)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def choice := include_str "fixtures/contract_choice/main.thor"
def changed := substitute choice "    fmt.println(part[0])\n    step(b)"
  "    step(b)\n    fmt.println(part[0])"
def paired := [Blocks.newline 0, Blocks.newline 1]

-- Same two allocations, same mutation. The last use, chosen source,
-- and intervening exclusive access must all matter.
example : trial choice 120 500 = some paired := by decide +kernel
example : fault changed = some ("contract-exclusive",(390,394),[]) := by decide +kernel
example : trial (substitute changed "len(a) > len(b)" "true") 120 500 =
    some paired := by decide +kernel
example : fault (substitute changed "len(a) > len(b)" "false") =
    some ("contract-exclusive",(380,384),[]) := by decide +kernel
example : fault (substitute (substitute changed "    step(b)" "    second :> part[:]; step(b)")
    "println(part[0])" "println(second[0])") =
    some ("contract-exclusive",(409,415),[]) := by decide +kernel
example : fault (substitute (substitute (substitute choice ".read(a)" ".exclusive(a)") "step(b)" "step(a)")
    "    fmt.println(part[0])" "    fmt.println(a[0])\n    fmt.println(part[0])") =
    some ("contract-exclusive",(405,409),[]) := by decide +kernel

def guardText := include_str "fixtures/contract_guard/main.thor"
def result := [Blocks.newline 3]
example : trial guardText 120 500 = some result := by decide +kernel
example : trial (substitute guardText "drop(a, false)" "drop(a, true)") 120 500 =
    some result := by decide +kernel
example : trial (substitute (substitute (substitute guardText "if ok}" "if !ok}")
    "delete(xs); return true }; return false" "delete(xs); return false }; return true")
    "if !ok {" "if ok {") 120 500 = some result := by decide +kernel
example : fault (substitute guardText "if !ok" "if ok") =
    some ("contract-check",(260,261),[(229,243)]) := by decide +kernel
example : fault (substitute guardText "if !ok" "ok = false; if !ok") =
    some ("contract-check",(273,274),[(229,243)]) := by decide +kernel
example : fault (substitute guardText "return true" "return false") =
    some ("contract-guard",(123,162),[]) := by decide +kernel
example : fault (substitute guardText "if dispose { delete(xs); return true }; return false"
    "delete(xs); return false") = some ("contract-guard",(33,62),[]) := by decide +kernel

end Production.Standard.Packages.ContractExample
