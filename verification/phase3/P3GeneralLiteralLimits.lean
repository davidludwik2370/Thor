import P3GeneralLiteralCases
import P3GeneralEmbeddedLimits

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 90000
set_option maxHeartbeats 180000000

-- A missed typing derivation by itself is not a diagnostic. The
-- corresponding command tests check the reasons and original spans.
theorem literalLimits :
    [fieldChange sm_lengths "len(part)" "true",
     fieldChange sm_length "count(xs[1:])" "\"x\"",
     fieldChange sm_branch "count(n)" "missing",
     fieldChange sm_zeros "make([]int, n)" "make([]int, n == 0)",
     fieldChange sl_static "fmt.println(literal)" "literal[0] = 42",
     fieldChange sl_typed "fmt.println(data)" "data[1] = 2",
     fieldChange sl_shared "8, 3, 5" "8, true, 5",
     fieldChange sl_context "11, 7" "11, \"abc\"",
     fieldChange sl_dynamic "defer fmt.println(data)" "data[0] = 4",
     fieldChange sl_empty "fmt.println(len(also))" "copy(also, zero)",
     fieldChange sl_shared "numbers[1] = 42" "frozen[1] = 42",
     fieldChange sl_alias "fmt.println(sum(literal))" "v := literal\n    fmt.println(v)",
     fieldChange sl_typed "11, 7" "11, 18446744073709551616",
     fieldChange sl_returned "xs :>" "xs :="].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- Keep invalid memory accesses in the reference machine only. Each
-- requires an actual attempted access, not a failed parse or a timeout.
def sl_dead : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nmake_row :: proc() -> []int { a := []int{7,8}; return a }\nmain :: proc() { xs := make_row(); fmt.println(xs[0]) }\n")]

def sl_gone : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nmain :: proc() { a := []int{9}; b := a; delete(b) }\n")]

def sl_defGone : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nmain :: proc() { a := []int{9}; defer delete(a) }\n")]

def sl_later : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nmake_row :: proc() -> []int { a := []int{7,8}; return a[1:] }\nmain :: proc() { xs := make_row(); fmt.println(xs[0]) }\n")]

def sl_aliasgone : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nmake_row :: proc() -> []int { a := []int{7,8}; b := a; return b }\nmain :: proc() { xs := make_row(); fmt.println(xs[0]) }\n")]

def sl_readgone : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nmake_row :: proc(i: int) -> []int { a :> []int{i,8}; return a }\nmain :: proc() { xs :> make_row(7); fmt.println(xs[0]) }\n")]

def sl_twice : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nmain :: proc() {\n    data := make([]int, 2)\n    other := data\n    other[1] = 27\n    fmt.println(data)\n    delete(other)\n    delete(data)\n}\n")]

theorem literalEscape :
    FailsAt sl_dead ("/p/main.thor",136,141) ∧
    FailsAt sl_aliasgone ("/p/main.thor",144,149) ∧
    FailsAt sl_later ("/p/main.thor",140,145) ∧
    FailsAt sl_readgone ("/p/main.thor",143,148) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

theorem literalRelease :
    FailsAt sl_gone ("/p/main.thor",71,80) ∧
    FailsAt sl_defGone ("/p/main.thor",69,78) ∧
    FailsAt sl_twice ("/p/main.thor",155,167) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

theorem literalObservations :
    Compare.fresh sl_shared ≠ some (printed ["[8, 3, 5]","[8, 3, 5]"]) ∧
    Compare.fresh sl_order ≠ some (printed ["3","2","1","[11, 12, 13]"]) ∧
    Compare.fresh sl_order ≠ some (printed ["1","2","2","3","[11, 12, 13]"]) ∧
    Compare.fresh sl_recursive ≠ some (printed ["70","10","4"]) ∧
    Compare.fresh sl_storage ≠ some (printed ["[2, 2, 3]","[3, 2, 3]"]) ∧
    Compare.fresh sl_instance ≠ some (printed ["[1, 2]","[1, 2]","[1, 2]"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
