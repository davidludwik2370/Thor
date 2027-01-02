import P3GeneralFloatCases
import P3GeneralFieldCases
import P3GeneralFloatProofs

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


-- Check invalid source edits independently of native diagnostics.
-- A missing formation derivation is not a compiler diagnostic.

theorem stageScope :
    [fieldChange fp_tag "#run " "",
     fieldChange fp_tag "#run math.sqrt(9.0)" "1 + math.sqrt(9.0)",
     fieldChange fp_tag "#run math.sqrt(9.0)" "math.sqrt(9.0) + #run math.sqrt(9.0)",
     fieldChange fp_tag "math.sqrt(9.0)" "math.sqrt(9.0, 4.0)",
     fieldChange fp_tag "K :: #run math.sqrt(9.0)" "#assert(math.sqrt(9.0) == 3)\nK :: 3"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem floatSelection :
    [fieldChange fp_directro "sqrt(2.0)" "sqrt(2)",
     fieldChange fp_directro "sqrt(2.0)" "sqrt(false)",
     fieldChange fp_single "x:f32" "x:f64",
     fieldChange fp_typed "x / 4" "x / y",
     fieldChange fp_rounded "x+1" "x+true"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem arrayShapes :
    [fieldChange fp_equality "a != [true,true]" "a != [true,true,true]",
     fieldChange fp_equality "a != [true,true]" "a != [0,1]",
     fieldChange fp_changed "a == b" "a < b"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem typeAndValue :
    [fieldChange fp_mix "f32(x)" "f32(false)",
     fieldChange fp_root "C > 1.41" "C < 1.41",
     fieldChange fp_compose "alias.sqrt(n)" "alias.sqrt(true)",
     fieldChange fp_narrow "3/(-2)" "3/0",
     fieldChange fp_match "[a,b] == [a,a]" "[a,b] == [a,b,a]",
     fieldChange fp_single "A == root(n)" "A == f64(n)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

def finiteResult (fs : Files) := confirm api requested host (input fs .build) 4800

-- Negative roots, infinities and NaNs have no finite result. Reaching
-- the operation must not derive even a failure or a safe execution.
-- The short-circuit fixture above keeps both arms dormant instead.
theorem outsideFinite :
    [fieldChange fp_lazy "x == 0 ||" "x != 0 ||",
     fieldChange fp_lazy "x != 0 &&" "x == 0 &&",
     fieldChange fp_large "x*y" "x*x",
     fieldChange fp_zero "a == -a" "a / a"].all
      (fun fs => (openMain fs).isSome && (finiteResult fs).isNone) ∧
    (openMain (fieldChange fp_tag "9.0" "-9.0")).isNone := by decide +kernel

-- Getting the final contents right is not sufficient. Pin the result of
-- comparison, the point at which the array is read and the operand order.
theorem changedObservation :
    finiteResult fp_moment ≠ some (printed ["false [4, 8]"]) ∧
    finiteResult fp_expr ≠ some (printed ["false [4, 8]"]) ∧
    finiteResult fp_direct ≠ some (printed ["false [4, 8]"]) ∧
    finiteResult fp_indirect ≠ some (printed ["false [4, 8, 6]"]) ∧
    finiteResult fp_order ≠ some (printed ["421 3"]) ∧
    finiteResult fp_numeric ≠ some (printed ["0.3 true 0 true"]) := by decide +kernel

open Resolved.Core.Early in
theorem transportLimits :
    (floatRecover .single ⟨"f64",[49],[]⟩).isNone ∧
    (floatRecover .half ⟨"f16",[49,46,48],[]⟩).isNone ∧
    (floatRecover .double ⟨"f64",[78,97,78],[]⟩).isNone ∧
    (floatRecover .double ⟨"f64",[49,101,57,57,57],[]⟩).isNone ∧
    (floatRecover .single ⟨"f32",[45,48],[]⟩).isSome := by decide +kernel

end Production.Standard.General.Reference.Surface.Tests

namespace Production.Standard.General.Floating.Tests
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

-- Squared half-way points and their immediate neighbors at half
-- precision. Check both directions of a tie and the binade carry.
theorem rootMidpoints :
    rootMagnitude (Rat.divInt (2049^2-1) (2048^2)) .half = 1 ∧
    rootMagnitude (Rat.divInt (2049^2) (2048^2)) .half = 1 ∧
    rootMagnitude (Rat.divInt (2049^2+1) (2048^2)) .half = Rat.divInt 1025 1024 ∧
    rootMagnitude (Rat.divInt (2051^2) (2048^2)) .half = Rat.divInt 513 512 ∧
    rootMagnitude (Rat.divInt (4095^2) (2048^2)) .half = 2 := by decide +kernel

theorem rootExponents :
    rootMagnitude (Rat.divInt 1 (2^24)) .half = Rat.divInt 1 (2^12) ∧
    rootMagnitude (Rat.divInt 1 (2^1074)) .double = Rat.divInt 1 (2^537) ∧
    rootMagnitude (Rat.divInt 1 8) .double = Rat.divInt 6369051672525773 (2^54) ∧
    rootMagnitude (Rat.ofInt (2^1022)) .double = Rat.ofInt (2^511) := by decide +kernel

end Production.Standard.General.Floating.Tests
