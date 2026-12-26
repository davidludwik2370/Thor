import P3GeneralHelperCases
import P3GeneralLiteralLimits

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

-- An unavailable reading differs from a proof of source rejection.
-- The companion command tests require the compiler's error and span.
theorem pointerModes :
    [fieldChange pt_twice "x := 2" "x :> 2",
     fieldChange pt_pure "use_local :: fn(n: int) -> int { y: int; set(&y); return y+n }\nmain :: proc() {\n    x := 4\n    fmt.println(use_local(x))\n}\n" "use_local :: fn(n: ^int) -> int { y: int; set(&y); return y+n^ }\nmain :: proc() {\n    x := 4\n    fmt.println(use_local(&x))\n}\n",
     fieldChange pt_bool "x := true" "x := 1",
     fieldChange pt_local "set(&y)" "set(y)",
     fieldChange pt_element "xs := [3]int" "xs :> [3]int",
     fieldChange pt_pure "set(&y)" "set(&(y+n))",
     fieldChange pt_local "set(&y)" "set(&5)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem helperEffects :
    [fieldChange pt_pure "dst^ = 7" "fmt.println(dst^); dst^ = 7",
     fieldChange pt_pure "dst^ = 7" "defer fmt.println(dst^); dst^ = 7",
     fieldChange pt_indirect "dst^ += n" "fmt.println(n); dst^ += n",
     fieldChange pt_pure "dst^ = 7" "if dst^ == 42 { fmt.println(1) }; dst^ = 7",
     fieldChange pt_recur "p^ += 1" "fmt.println(n); p^ += 1"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem helperBorrow :
    [fieldChange pt_read "return xs[0]" "xs[0] = 3; return xs[0]",
     fieldChange pt_pureLoop "increase(local)" "increase(input)",
     fieldChange pt_pureLoop "local ~:=" "local :=",
     fieldChange pt_pureLoop "increase(local)" "other := input; increase(other)",
     fieldChange pt_pureLoop "increase(local)" "increase(local); delete(local)",
     fieldChange pt_read "return xs[0]" "delete(xs); return 5"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- The right side is evaluated once before loading the captured place.
-- Replacing a compound store by an ordinary binary expression changes
-- this order. The expected results intentionally differ.
theorem updateOrder :
    execution pt_plus = some (printed ["12"]) ∧
    execution pt_explicit = some (printed ["8"]) ∧
    execution pt_computed = some (printed ["[6, 4] 1"]) ∧
    execution pt_computed ≠ some (printed ["[2, 4] 1"]) ∧
    execution pt_deferred = some (printed ["12"]) ∧
    execution pt_deferred ≠ some (printed ["7"]) := by decide +kernel

def pt_dead_after : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a := make([]int,2)\n    p := &a[0]\n    delete(a)\n    fmt.println(p^)\n}\n")]

def pt_dead_grow : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a ~:= make([dynamic]int,1)\n    p := &a[0]\n    append(&a,7)\n    fmt.println(p^)\n}\n")]

def pt_dead_held : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nwrite :: proc(p: ^int) { p^ = 8 }\nmain :: proc() {\n    a := make([]int,1)\n    p := &a[0]\n    delete(a)\n    write(p)\n}\n")]

def pt_dead_forward : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nwrite :: proc(p: ^int) { p^ = 8 }\nhold :: proc(q: ^int) { defer write(q) }\nmain :: proc() {\n    a ~:= make([dynamic]int,1)\n    p := &a[0]\n    reserve(&a,4)\n    hold(p)\n}\n")]

def pt_dead_release : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nremove :: proc(a: []int,p: ^int) { defer p^ += 1; delete(a) }\nmain :: proc() {\n    a := make([]int,1)\n    remove(a,&a[0])\n}\n")]

def pt_dead_lateRhs : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nremove :: proc(xs: []int) -> int { delete(xs); return 2 }\nmain :: proc() {\n    a := make([]int,1)\n    p := &a[0]\n    p^ += remove(a)\n}\n")]

def pt_dead_order : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nwho :: proc() -> int { fmt.println(\"index\"); return 5 }\nset :: proc(p: ^int) { p^ = 2 }\nmain :: proc() {\n    a := [2]int{1,2}\n    set(&a[who()])\n}\n")]

-- The owner can expire between taking the address and accessing it.
-- These tests require an actual invalid transition in the model.
theorem pointerReadSites :
    FailsAt pt_dead_after ("/p/main.thor",117,119) ∧
    FailsAt pt_dead_grow ("/p/main.thor",128,130) ∧
    FailsAt pt_dead_lateRhs ("/p/main.thor",148,150) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

theorem pointerHelperSites :
    FailsAt pt_dead_held ("/p/main.thor",56,58) ∧
    FailsAt pt_dead_forward ("/p/main.thor",56,58) ∧
    FailsAt pt_dead_release ("/p/main.thor",72,74) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

theorem pointerCheckBeforeCall :
    (execution pt_dead_order).map (·.output) = some (printed ["index"]).output ∧
    (execution pt_dead_order).map (·.result) = some (.trapped ("/p/main.thor",166,174) "bounds") := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
