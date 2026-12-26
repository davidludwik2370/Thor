import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000

def namedModule : Files := [("main.thor",include_str "fixtures/use-namespace/main.thor")]
def directOnly : Files := [("main.thor",include_str "fixtures/use-hidden/main.thor")]
def multiSelect : Files := [("main.thor",include_str "fixtures/use-picked/main.thor")]
def importedView : Files := [("main.thor",include_str "fixtures/use-select-strings/main.thor")]
def importedText : Files := [("main.thor",include_str "fixtures/use-qualified/main.thor")]
def scopedName : Files := [("main.thor",include_str "fixtures/use-scope/main.thor")]
def fileAliases : Files := [("main.thor",include_str "fixtures/use-alias-cross/main.thor"),
  ("helper.thor",include_str "fixtures/use-alias-cross/helper.thor")]

def inlineThenLines : Flow.Answer :=
  let lines := printed ["3","done"]
  {lines with output := Effect.io "stdout" (ThorFrontResolve.spelling "value=") :: lines.output}

theorem selectedCommands :
    Obligations namedModule (printed ["1","ok 2"]) ∧
    Obligations directOnly (printed ["[-2, -1, 0]"]) ∧
    Obligations multiSelect inlineThenLines := by
  refine ⟨fromFiles (n := 1300) ?_ ?_ ?_,fromFiles (n := 1300) ?_ ?_ ?_,
    fromFiles (n := 1300) ?_ ?_ ?_⟩ <;> decide +kernel

theorem stringImports :
    Obligations importedView (printed ["true true false"]) ∧
    Obligations importedText (printed ["true true false","7"]) ∧
    execution importedView ≠ some (printed ["true false false"]) := by
  refine ⟨fromFiles (n := 1300) ?_ ?_ ?_,fromFiles (n := 1300) ?_ ?_ ?_,?_⟩ <;> decide +kernel

theorem restoredImport :
    Obligations scopedName (printed ["before","nested","closing nested","after"]) ∧
    execution scopedName ≠ some (printed ["before","nested","after","closing nested"]) := by
  refine ⟨fromFiles (n := 1300) ?_ ?_ ?_,?_⟩ <;> decide +kernel

-- Ordinary loading sorts the source names. Only that order is a
-- command witness. Resolution itself is also tested in the other order.
theorem aliasScopes :
    Obligations fileAliases.reverse (printed ["3","5","7"]) ∧
    confirm api requested host (input fileAliases .build) 1300 = some (printed ["3","5","7"]) ∧
    modes.all (loaded fileAliases) = false ∧
    execution multiSelect ≠ some (printed ["value=","3","done"]) := by
  refine ⟨fromFiles (n := 1300) ?_ ?_ ?_,?_,?_,?_⟩ <;> decide +kernel

def withImports (imports body : String) : Files :=
  [("main.thor","package main\n" ++ imports ++ "\nmain :: proc() {" ++ body ++ "}\n")]

-- Absence of a source interpretation is deliberately weaker than a
-- compiler diagnostic. In particular, wildcards need all the exports.
theorem unresolvedImports :
    (openMain (withImports "import _ \"core:fmt\" / println" "fmt.println(1)")).isSome = false ∧
    (openMain (withImports "import target \"core:fmt\"" "fmt.println(1)")).isSome = false ∧
    (openMain (withImports "import \"core:fmt\" / print" "println(1)")).isSome = false ∧
    (openMain (withImports "import \"core:fmt\" / println" "println := 0; println(1)")).isSome = false ∧
    (openMain (withImports "import t \"core:fmt\"" "t := 0; t.println(1)")).isSome = false ∧
    (openMain (withImports "import \"core:fmt\" / println, println" "println(1)")).isSome = false ∧
    (openMain (withImports "import s \"core:fmt\"\nimport s \"core:strings\"" "s.println(1)")).isSome = false ∧
    (openMain (withImports "import * \"core:fmt\"" "println(1)")).isSome = false ∧
    (openMain (withImports "import \"core:fmt\" / has_prefix" "fmt.println(1)")).isSome = false ∧
    (openMain (withImports "import \"core:fmt\"\nimport \"core:strings\""
      "fmt.println(strings.has_prefix(3, \"a\"))")).isSome = false ∧
    (openMain (withImports "import \"core:fmt\" / println" "other()" ++
      [("other.thor","package main\nother :: proc() {println(3)}\n")])).isSome = false ∧
    (openMain (withImports "import \"core:fmt\" / println\nprintln :: 2" "fmt.println(1)")).isSome = false := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
