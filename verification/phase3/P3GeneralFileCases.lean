import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 125000000

def files_spelling : Files := [("count_test.thor",include_str "fixtures/pick-spelling/count_test.thor"),
    ("main_42.thor",include_str "fixtures/pick-spelling/main_42.thor"),
    ("name_arm32.thor",include_str "fixtures/pick-spelling/name_arm32.thor")]

def files_tags : Files := [("alternative.thor",include_str "fixtures/pick-tags/alternative.thor"),
    ("main.thor",include_str "fixtures/pick-tags/main.thor"),
    ("selected.thor",include_str "fixtures/pick-tags/selected.thor"),
    ("tests.thor",include_str "fixtures/pick-tags/tests.thor")]

def files_capture : Files := [("main.thor",include_str "fixtures/pick-capture/main.thor"),
    ("other.thor",include_str "fixtures/pick-capture/other.thor")]

theorem filesSelected :
    Obligations files_spelling (printed ["13"]) ∧
    Obligations files_tags (printed ["18"]) ∧
    Obligations files_capture (printed ["2 + 5 7"]) ∧
    execution files_capture = some (printed ["2 + 5 7"]) ∧
    execution files_capture ≠ some (printed ["2+5 7"]) := by
  refine ⟨fromFiles (n := 600) ?_ ?_ ?_,fromFiles (n := 600) ?_ ?_ ?_,
    fromFiles (n := 600) ?_ ?_ ?_,?_,?_⟩ <;> decide +kernel

def byName (file : String) (source : String := "package main\n") (dir : Bool := true) :=
  (Selection.document (Selection.target "linux" "amd64") dir
    ⟨"/p",file,ThorFrontResolve.spelling source⟩).map Option.isSome

theorem selectedNames :
    byName "demo_test.thor" = some true ∧ byName "job_AMD64_linux.thor" = some true ∧
    byName "math_linux_arm64.thor" = some false ∧
    byName "math_arm64_linux.thor" = some false ∧
    byName "demo_amd64.thor" = some true ∧
    byName "demo_darwin.thor" "not a header" = some false ∧
    byName "a-b_2.thor" = some true ∧
    byName "demo_amd64_darwin.thor" "package main" false = some true ∧
    byName ".hidden.thor" = some false ∧
    byName "main.odin" = none := by decide +kernel

theorem selectedHeaders :
    byName "a.thor" "#+build linux amd64\npackage main" = some true ∧
    byName "a.thor" "#+build linux !amd64\npackage main" = some false ∧
    byName "a.thor" "#+build darwin, linux\n#+build !arm64\npackage main" = some true ∧
    byName "a.thor" "#+build linux\n#+build arm64\npackage main" = some false ∧
    byName "a.thor" "#+test\npackage main\n{" = some false ∧
    byName "a.thor" "// #+ignore\npackage main" = some true ∧
    byName "a.thor" "#+build linux /* a */\npackage main" = some true ∧
    byName "a.thor" "#+build nowhere\npackage main" = none ∧
    byName "a.thor" "#+vet no_alloc\npackage main" = some true ∧
    byName "a.thor" "#+vet no_alloc,other\npackage main" = none ∧
    byName "a.thor" "#+private file\npackage main" = none ∧
    byName "a.thor" "#+feature optional\npackage main" = none := by decide +kernel

def splitTargets : Files :=
  [("main.thor","package main\nimport \"core:fmt\"\nmain :: proc() { fmt.println(answer()) }\n"),
   ("part_amd64_linux.thor","package main\nanswer :: fn() -> int { 13 }\n"),
   ("part_darwin_arm64.thor","package main\nanswer :: fn() -> int { 23 }\n")]

theorem reselected :
    execution splitTargets = some (printed ["13"]) ∧
    confirm api requested {host with host := ("macos","aarch64")}
      (input splitTargets .build) 600 = some (printed ["23"]) ∧
    confirm api requested {host with host := ("linux","arm64")}
      (input splitTargets .build) 600 = none ∧
    (openMain (files_tags ++ [("extra.thor","package main\nANSWER :: 2\n")])).isNone ∧
    (openMain (files_tags ++ [("extra.thor","#+build arm64\npackage main\n{\n")])).isSome ∧
    (openMain (files_tags ++ [("extra.thor","#+build linux\npackage main\n{\n")])).isNone := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
