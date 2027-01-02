import P3GeneralGrowCases
import P3GeneralLiteralLimits

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

theorem growLimits :
    [fieldChange gr_lock "fmt.println(len(a), cap(a), a[:])" "append(&a, 2)",
     fieldChange gr_empty "append(&a, 5)" "append(&a, true)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

def gr_bad_stale : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a ~:= make([dynamic]int, 1)\n    v := a[:]\n    append(&a, 3)\n    fmt.println(v[0])\n}\n")]

def gr_bad_dead : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a := make([dynamic]int, 1)\n    b := a\n    delete(a)\n    fmt.println(b)\n}\n")]

def gr_bad_double : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a := make([dynamic]int, 2)\n    b := a\n    delete(a)\n    delete(b)\n}\n")]

def gr_bad_spread : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a ~:= make([dynamic]int, 2)\n    append(&a, ..a[:])\n    fmt.println(a)\n}\n")]

def gr_bad_unscoped : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a ~:= make([dynamic]int, 1)\n    delete(a)\n}\n")]

def gr_bad_reserved : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a ~:= make([dynamic]int,1,3)\n    v := a[:]\n    reserve(&a, 5)\n    fmt.println(v[0])\n}\n")]

def gr_bad_negative : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a ~:= make([dynamic]int, -1)\n    fmt.println(a)\n}\n")]

def gr_bad_cap : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a ~:= make([dynamic]int, 2, 1)\n    fmt.println(a)\n}\n")]

def gr_bad_bounds : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a ~:= make([dynamic]int,1,3)\n    fmt.println(a[2])\n}\n")]

def gr_bad_nopop : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a ~:= make([dynamic]int,0,3)\n    fmt.println(pop(&a))\n}\n")]

-- Require the invalid transition at its own source location. Unsupported
-- syntax and a stuck derivation must fail these tests.
theorem growDangling :
    FailsAt gr_bad_stale ("/p/main.thor",129,133) ∧
    FailsAt gr_bad_reserved ("/p/main.thor",131,135) ∧
    FailsAt gr_bad_spread ("/p/main.thor",85,103) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

theorem growExpired :
    FailsAt gr_bad_dead ("/p/main.thor",109,123) ∧
    FailsAt gr_bad_double ("/p/main.thor",109,118) ∧
    FailsAt gr_bad_unscoped ("/p/main.thor",53,54) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

theorem growInvalidSize :
    Obligations gr_bad_negative
      ⟨[],.trapped ("/p/main.thor",59,81) "Invalid dynamic array parameters for make",Literal.initial⟩ ∧
    Obligations gr_bad_cap
      ⟨[],.trapped ("/p/main.thor",59,83) "Invalid dynamic array parameters for make",Literal.initial⟩ := by
  refine ⟨fromFiles (n := 480) ?_ ?_ ?_,fromFiles (n := 480) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growEmptyOrShort :
    (execution gr_bad_bounds).map (·.result) = some (.trapped ("/p/main.thor",98,102) "bounds") ∧
    (execution gr_bad_nopop).map (·.result) =
      some (.trapped ("/p/main.thor",98,105) "pop of empty dynamic array") := by
  decide +kernel

-- A typed argument captures its header before append. Check both
-- spellings against the old late-load result and require successful replay.
theorem typedHeaders :
    let before := some (printed ["[0] 1 [0, 2]"])
    confirm api requested host (input gr_named .build) 4800 = before ∧
    confirm api requested host (input gr_snaps .build) 4800 = before ∧
    before ≠ some (printed ["[0, 2] 1 [0, 2]"]) := by
  decide +kernel

-- Distinguish passed locations from evaluated expressions, length from
-- capacity, a snapshot view from the header, and scalar from spread growth.
theorem growMutations :
    execution gr_lens = some (printed ["2 [0] [0, 2] 1 [0, 2] 2"]) ∧
    execution gr_lens ≠ some (printed ["1 [0] [0] 1 [0, 2] 2"]) ∧
    execution gr_spread1 = some (printed ["[0, 4] 1 10"]) ∧
    execution gr_spread1 ≠ some (printed ["[0, 4] 1 8"]) ∧
    execution gr_snapshotCall = some (printed ["112"]) ∧
    execution gr_snapshotCall ≠ some (printed ["212"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
