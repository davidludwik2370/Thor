import P3GeneralFieldCases
import P3GeneralGroupCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


theorem staticShapes :
    [fieldChange sw_pair "7,\"seven\"" "7",
     fieldChange sw_pair "7,\"seven\"" "7,8,9",
     fieldChange sw_pair "7,\"seven\"" "7,",
     fieldChange sw_pair "7,\"seven\"" "break",
     fieldChange sw_pair "missing,missing" "break",
     fieldChange sw_pair "missing,missing" "",
     fieldChange sw_pair "7,\"seven\"" "n:=3; n,4",
     fieldChange sw_pair "case: missing,missing" "case true: 1,2"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem staticBadBindings :
    [fieldChange sw_pair "A,B ::" "A,A ::",
     fieldChange sw_pair "true" "missing",
     fieldChange sw_pair "true" "false",
     fieldChange sw_pkgblank "7, 9" "missing,9",
     fieldChange sw_bothblank "3, 4" "1, missing",
     fieldChange sw_depends "B+3,5" "B+3,missing",
     fieldChange sw_localref "B+1,7" "B+1,missing",
     fieldChange sw_localref "A,B ::" "A,A ::",
     fieldChange sw_typecase "4,5" "128,5"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem staticBadResults :
    [fieldChange sw_order "3,4" "3",
     fieldChange sw_mask "7,8" "7,missing",
     fieldChange sw_mark "true: 3" "true: false",
     fieldChange sw_skip "a,b=#" "a,b:=#",
     fieldChange sw_reassign "b,a" "b",
     fieldChange sw_returns "case: missing" "case: break",
     fieldChange sw_active "case 1:" "case 1: 4, false\ncase 1:",
     fieldChange sw_effects "next(&n),next(&n),next(&n)" "next(&n),next(&n)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- Cycles in the selector may not be resolved using any value from
-- the group being selected. Inside the chosen arm a cycle still
-- requires an actual base case. Forward dependencies alone are fine.
theorem staticCycles :
    [fieldChange sw_active "#switch 1" "#switch A",
     fieldChange sw_simple "3,4" "B,A",
     fieldChange sw_reverse "B,5" "B,A",
     fieldChange sw_external "A+2" "B+2",
     fieldChange sw_localref "B+1,7" "B+1,A"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- A missing result never counts as evidence against a wrong one.
-- Test partial writes, omitted or repeated index calls, stale scopes,
-- accidental sequential assignment and elision at a blank position.
theorem staticCounterexamples :
    [(sw_double, "[1, 2] 0"), (sw_double, "[1, 2] 1"),
     (sw_double, "[1, 2] 4"), (sw_double, "[8, 2] 2"),
     (sw_each, "[8, 9] 4"), (sw_visit, "[1, 2] 0"),
     (sw_localshadow, "4 9"), (sw_swap, "2 2"), (sw_effects, "1 2 2")].all
      (fun (fs,wrong) => (confirm api requested host (input fs .build) 4800).any
        fun answer => decide (answer ≠ printed [wrong])) := by decide +kernel

-- Legal but still outside the general reader. Keep the holes distinct
-- from mandatory errors, even when the reader stops at the same layer.
theorem staticBoundary :
    (openMain (fieldChange sw_active "#switch 1" "#switch #config(TEST, 1)")).isNone ∧
    (openMain (fieldChange (fieldChange sw_localref "B+1,7" "int,bool") "fmt.println(A,B)" "a:A=2; b:B=true; fmt.println(a,b)")).isNone := by decide +kernel

theorem stoppingErrors :
    [fieldChange sw_before "unreachable()" "unreachable(1)",
     fieldChange sw_before "n+2" "unreachable()",
     fieldChange sw_returnpack "panic(\"no\")" "panic()",
     fieldChange sw_returnpack "7,\"ok\"" "7",
     fieldChange sw_shadowed "->int{return 7}" "{}",
     fieldChange sw_capture "panic(\"wrong order\")" "unreachable(n)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- A selected stop is neither a normal branch nor a local return.
-- Require the actual call spans, and no output from the pending defer.
theorem stoppingSites :
    (confirm api requested host (input (fieldChange sw_before "n:=3" "n:=1") .build) 4800).map
      (fun a => (a.output,a.result)) =
      some ([], .trapped ("/p/main.thor",82,95) "unreachable") ∧
    (confirm api requested host (input (fieldChange sw_armdefer "false" "true") .build) 4800).map
      (fun a => (a.output,a.result)) =
      some ([], .trapped ("/p/main.thor",99,111) "bad") := by
  decide +kernel

-- The former missing string cell case must now evaluate. Substituting
-- a Boolean for the string must still fail formation at the same store.
theorem stoppingStorageBoundary :
    let mixed := fieldChange (fieldChange sw_integerarm "1,0" "1,\"first\"")
      "8,11" "8,\"eight\""
    confirm api requested host (input mixed .build) 4800 = some (printed ["8 eight"]) ∧
    (openMain (fieldChange mixed "\"eight\"" "false")).isNone := by decide +kernel

end Production.Standard.General.Reference.Surface.Tests
