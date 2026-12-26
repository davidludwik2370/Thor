import P3ArithmeticCases
import P3Stops

namespace Production.Standard.Packages.Operations
open PartC
open Calibration (visit trial)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 95000000

def unary (s : String) :=
  "package main\nvalue :: proc(n: int) -> int { return " ++ s ++
  " }\nmain :: proc() { if value(4) == 10 { return } }\n"

-- Only the exponent has to be constant to establish the error.
theorem negative : errors (unary "n ** -1") =
    some [causeAt "expr-power" 51 58] := by decide +kernel
example : errors (unary "n ** (1-2)") =
    some [causeAt "expr-power" 51 61] := by decide +kernel

def dynamicPower := "package main\nimport \"core:fmt\"\n" ++
  "value :: proc(n: int) -> int {return 2 ** n}\n" ++
  "main :: proc() { fmt.println(value(-2)) }\n"

def trapSite (s : String) : Option Site := do
  let ans ← Stops.completed s 80 180
  let .trapped whereAt "negative integer exponent" := ans.result | none
  guard ans.output.isEmpty
  return whereAt

example : trapSite dynamicPower = some ("/p/main.thor",68,74) := by decide +kernel

def test (s : String) := unary (s ++ " ? n : -1")
def conflict (lo hi : Nat) :=
  causeAt "expr-membership" lo hi [("/p/main.thor",51,52)]

-- The typed needle supplies context. In the absence of a context
-- the first element can instead disagree with the needle itself.
example : errors (test "n in [true, false]") =
    some [conflict 57 61,conflict 63 68] := by decide +kernel
example : errors (test "1 in [true, 1]") =
    some [causeAt "expr-membership" 51 65,conflict 63 64] := by decide +kernel
example : errors (test "n in [2]bool{true, false}") =
    some [causeAt "expr-membership" 51 76] := by decide +kernel
example : errors (test "1 in [2]int{true, 1}") =
    some [causeAt "expr-membership" 63 67] := by decide +kernel

-- Empty typed membership is defined. Zero-candidate extrema, a bad
-- arity and an unresolved predicate do not silently produce a value.
example : trial (test "n in []") 80 180 = some [] := by decide +kernel
example : trial (unary "min(**[1, 2])") 80 180 = some [] := by decide +kernel
example : (visit (unary "max(**[])")).isNone := by decide +kernel
example : (visit (test "n in [3]int{1, 2}")).isNone := by decide +kernel
example : (visit (change "T in [Missing]")).isNone := by decide +kernel

-- Exact constants have a different width policy from runtime words.
example : Choice.exactPower 0 0 = some 1 := by decide +kernel
example : Choice.exactPower (-1) (2^110+1) = some (-1) := by decide +kernel
example : Choice.exactPower (-2) 127 = some (-(2^127)) := by decide +kernel
example : Choice.exactPower 2 128 = none := by decide +kernel
example : Calls.Arithmetic.signedPower 2 (64 : BitVec 64) = some 0 := by decide +kernel

end Production.Standard.Packages.Operations
