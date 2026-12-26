import P3GeneralDeliveryCases
import P3GeneralLiteralLimits

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 250000000

-- These do not acquire executable semantics on this route. The
-- command tests separately require the diagnostic and its source span.
theorem deliveryLimits :
    [fieldChange ow_pure "slice.clone(xs[1:])" "xs[:]",
     fieldChange ow_pure "slice.clone(xs[1:])" "copy := xs; return copy",
     fieldChange ow_moving "slice.clone(work)" "work",
     fieldChange ow_moving "return slice.clone(work)" "b := work; return b",
     fieldChange ow_terminal "fmt.println(a)" "a[0] = 4",
     fieldChange ow_debt "return own" "return slice.clone(xs)",
     fieldChange ow_debt "return own" "if len(own) > 0 { return slice.clone(xs) }\n    return own",
     fieldChange ow_debt "own[1] = 11" "other := slice.clone(xs)\n    other[0] = 2\n    own[1] = 11",
     fieldChange ow_debt "return own" "return own[1:]"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- Distinguish a proven invalid access from missing source rules. All
-- examples below must have a reachable failing transition.
def ow_borrowed : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nmake_copy :: proc(xs: []int) -> []int { return xs[1:] }\nmain :: proc() {\n    xs := []int{2, 3, 4}\n    a ~:= make_copy(xs)\n    a[0] += 7\n    fmt.println(a, xs)\n}\n")]

def ow_identity : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nmake_copy :: proc(xs: []int) -> []int { return xs }\nmain :: proc() {\n    xs := []int{2, 3, 4}\n    a ~:= make_copy(xs)\n    a[0] += 7\n    fmt.println(a, xs)\n}\n")]

def ow_copied : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nmake_copy :: proc(xs: []int) -> []int { a := xs; return a }\nmain :: proc() {\n    xs := []int{2, 3, 4}\n    a ~:= make_copy(xs)\n    a[0] += 7\n    fmt.println(a, xs)\n}\n")]

def ow_mixed : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nimport \"core:slice\"\nmake_copy :: proc(xs: []int) -> []int { if len(xs) > 0 { return xs }; return slice.clone(xs) }\nmain :: proc() {\n    xs := []int{2, 3, 4}\n    a ~:= make_copy(xs)\n    a[0] += 7\n    fmt.println(a, xs)\n}\n")]

def ow_premature : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nnew_row :: proc() -> []int { a := make([]int, 3); defer delete(a); return a }\nmain :: proc() {\n    a ~:> new_row()\n    fmt.println(a)\n}\n")]

def ow_duplicate : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nnew_row :: proc() -> []int { return make([]int, 3) }\nmain :: proc() {\n    a ~:> new_row()\n    delete(a)\n}\n")]

def ow_release : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nnew_row :: proc() -> []int { return make([]int, 3) }\nmain :: proc() {\n    a ~:= new_row()\n    delete(a)\n}\n")]

def ow_shadow : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nclone :: proc(xs: []int) -> []int { return xs[:] }\nmain :: proc() {\n    a := []int{1,2}\n    b ~:= clone(a)\n    fmt.println(b)\n}\n")]

theorem borrowedDelivery :
    FailsAt ow_borrowed ("/p/main.thor",133,134) ∧
    FailsAt ow_identity ("/p/main.thor",129,130) ∧
    FailsAt ow_copied ("/p/main.thor",137,138) ∧
    FailsAt ow_mixed ("/p/main.thor",192,193) ∧
    FailsAt ow_shadow ("/p/main.thor",123,124) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

theorem releasedDelivery :
    FailsAt ow_premature ("/p/main.thor",150,164) ∧
    FailsAt ow_duplicate ("/p/main.thor",105,106) ∧
    FailsAt ow_release ("/p/main.thor",105,106) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
