import P3GeneralImportCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

-- The lookup is authorized by the actual package roots. The spelling
-- alone cannot turn a local override into an SDK operation.
theorem shadowedRoots :
    let ctx := Packages.context host (input [] .build)
    Opened.authorized ctx "thor:basic" ∧
    !Opened.authorized {ctx with lib := {ctx.lib with installed := none}} "thor:basic" ∧
    !Opened.authorized {ctx with roots := [("thor","/other")]} "thor:basic" ∧
    Opened.authorized ctx "core:slice" ∧
    !Opened.authorized {ctx with roots := [("core","/other")]} "core:slice" ∧
    !Opened.authorized ctx "local/slice" ∧
    (declarations {host with resources := fun _ => none}
      (input (withImports "import * \"thor:basic\"" "print(1)") .build)).isNone := by
  decide +kernel

theorem serviceLimits :
    [withImports "import * \"thor:basic\"" "_parse_int(\"10\")",
     withImports "import * \"thor:basic\"" "print := 1; print(2)",
     withImports "import * \"thor:basic\"" "basic := 1; basic.print(2)",
     withImports "import _ \"thor:basic\" / print" "basic.print(2)",
     withImports "import _ \"thor:basic\" / sum" "print(2)",
     withImports "import * \"thor:basic\"\nimport \"core:fmt\" / print" "print(2)",
     withImports "import * \"thor:basic\"\nrange :: 2" "print(2)",
     withImports "import * \"thor:basic\"" "fmt.println(2)",
     withImports "import \"thor:basic\"" "basic.print(2,end=\"!\")",
     withImports "import \"thor:basic\"" "basic.print(basic.sum(2))",
     withImports "import \"core:slice\"" "a := [2]int{1,2}; b :> a[:]; slice.reverse(b)",
     withImports "import \"core:slice\"" "a := [2]int{1,2}; slice.reverse(a)",
     withImports "import \"core:slice\" / reverse" "a := [2]int{1,2}; reverse(a[:],a[:])",
     withImports "import * \"core:slice\"" "a := [2]int{1,2}; reverse(a[:])"].all
       (fun fs => (openMain fs).isNone) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
