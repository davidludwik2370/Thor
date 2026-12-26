import P3ArithmeticProofs
import P3CalibrationCases
import P3PackageCases

namespace Production.Standard.Packages.Operations
open PartC Flow
open Tests (substitute)
open Calibration (visit trial)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 95000000

def raw := include_str "fixtures/arithmetic/main.thor"

def output := ([-4,2,3,2,512,1,1,2,11,13,4,-3,-3,9,6,9,9,81] : List Int).map
  (fun i => Blocks.newline (BitVec.ofInt 64 i))

-- The first element already matches. The second still prints, as do
-- the operands of the exponentiation in left-to-right source order.
theorem ok : trial raw 150 900 = some output := by decide +kernel

def errors (s : String) : Option (List Cause) :=
  (visit s).map fun g => g.code.flatMap (fun f => f.2.errors)
def causeAt (name : String) (lo hi : Nat) (related : List Site := []) : Cause :=
  ⟨"check",name,("/p/main.thor",lo,hi),related⟩

def wrong := substitute raw "mark(1), mark(2)" "mark(1), true"
def issue := causeAt "expr-membership" 402 406 [("/p/main.thor",381,388)]
theorem mismatch : errors wrong = some [issue] := by decide +kernel

example : errors (substitute raw "b :> admit(2)" "b :> 1 in [1, true] ? 3 : 4") =
    some [causeAt "expr-membership" 293 297 [("/p/main.thor",284,285)]] := by decide +kernel

example : errors (substitute raw "b :> admit(2)" "b :> 2 ** -1") =
    some [causeAt "expr-power" 284 291] := by decide +kernel

def change (after : String) :=
  substitute raw "T in [int, Same] && T not_in [bool]" after

-- Neither an earlier matching instantiation nor a successful first
-- predicate suffices for the later one.
example : errors (change "T in [int]") =
    some [causeAt "expr-constraint" 104 114] := by decide +kernel

example : errors (change "T in [int, Same], T not_in [int]") =
    some [causeAt "expr-constraint" 122 136] := by decide +kernel

-- When joined by && this is one predicate. Preserve its full span
-- even though this compiler revision reports only the first test.
example : errors (change "T in [int, Same] && T not_in [int]") =
    some [causeAt "expr-constraint" 104 138] := by decide +kernel

end Production.Standard.Packages.Operations
