import P3GeneralPackCases
import P3GeneralRoutes

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000

def actual_written : Files := [("main.thor",include_str "fixtures/call-written/main.thor")]
def actual_default : Files := [("main.thor",include_str "fixtures/call-default/main.thor")]
def actual_group : Files := [("main.thor",include_str "fixtures/call-group/main.thor")]
def actual_infer : Files := [("main.thor",include_str "fixtures/call-infer/main.thor")]
def actual_context : Files := [("main.thor",include_str "fixtures/call-context/main.thor")]
def actual_capture : Files := [("main.thor",include_str "fixtures/call-capture/main.thor")]
def actual_external : Files := [("main.thor",include_str "fixtures/call-external/main.thor")]
def actual_gap : Files := [("main.thor",include_str "fixtures/call-gap/main.thor")]

theorem directArguments :
    Obligations omittedFiles (printed ["6"]) ∧
    Obligations actual_written (printed ["3","2","1","123","5","4","450","7","8","780"]) ∧
    Obligations actual_default (printed ["70","4","9","5"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem constantSlots :
    Obligations actual_group (printed ["sum","5","total","7"]) ∧
    Obligations actual_infer (printed ["score","24","overridden","15"]) ∧
    Obligations actual_gap (printed ["12"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem expressionCapture :
    Obligations actual_context (printed ["6","1 + 2","","explain(1 + 2)","10","5 + 1","4","explain(second = 4, first = 5 + 1)","10","3","7","explain(3, second = 7)"]) ∧
    Obligations actual_capture (printed ["12","step(12) + 3","1 + 2","override"]) ∧
    Obligations actual_external (printed ["4"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

-- Ill-typed or effectful defaults fail even when the call overrides
-- them. Both missing and repeated positions fail before the callee.
theorem invalidArguments :
    ["f :: proc(n: int = true) -> int { return n }\nmain :: proc() { fmt.println(f(2)) }",
     "f :: proc(n: int, k: int = 3) -> int { return n+k }\nmain :: proc() { fmt.println(f(2, n=1)) }",
     "f :: proc(n: int, k: int = 3) -> int { return n+k }\nmain :: proc() { fmt.println(f(k=2, 1)) }",
     "tick :: proc(n: int) -> int { fmt.println(n); return n }\nshow :: proc(n: int = tick(8)) -> int { return n }\nmain :: proc() { fmt.println(show(3)) }",
     "g :: proc(a: int, b :> #caller_expression(a)) -> string { return b }\nmain :: proc() { fmt.println(g(1, \"custom\")) }",
     "g :: proc(a, b: int = 3) -> int { return a+b }\nmain :: proc() { fmt.println(g()) }",
     "add :: proc(a: int, b: int = a) -> int { return a+b }\nmain :: proc() { fmt.println(add(4)) }",
     "g :: proc(a: int) -> int { return a }\nmain :: proc() { fmt.println(g()) }",
     "g :: proc(a: int = 1) -> int { return a }\nmain :: proc() { fmt.println(g(nonexistent=3)) }",
     "g :: proc(a: int, e :> #caller_expression(b)) {}\nmain :: proc() { g(1) }"].all
      (fun body => (openMain [("main.thor", "package main\nimport \"core:fmt\"\n" ++
        body ++ "\n")]).isNone) = true := by
  decide +kernel

theorem changedArguments :
    execution actual_written ≠ some (printed ["1","2","3","123","4","5","450","7","8","780"]) ∧
    execution actual_capture ≠ some (printed ["12","12","step(12) + 3","1 + 2","override"]) ∧
    execution actual_gap = some (printed ["12"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
