import P3GeneralPackCases
import P3GeneralGlobals
namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def packageChain : Files := [("main.thor",include_str "fixtures/env-chain/main.thor")]
def stringSteps : Files := [("main.thor",include_str "fixtures/env-stride/main.thor")]
def localWins : Files := [("main.thor",include_str "fixtures/env-shadow/main.thor")]
def acrossFiles : Files := [("main.thor",include_str "fixtures/env-file/main.thor"),
  ("source.thor",include_str "fixtures/env-file/source.thor")]
-- Retain the interacting rules in a small kernel witness. The unabridged
-- bundled program is compared separately by the executable audit.
def phrase : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\nX :: \"a\" * 3\nD :: #config(N,3)\n" ++
  "repeat :: proc($s: string, $n: int) -> string {return s*n}\n" ++
  "main :: proc() {assert(repeat(\"é😀\",2)==\"é😀é😀\");fmt.println(X,repeat(\"-\",D))}\n")]

theorem packageEffects :
    Obligations packageChain (printed ["na!na! long 3"]) ∧
    Obligations stringSteps (printed ["xyxy ","ok"]) ∧
    Obligations localWins (printed ["2 4 1"]) := by
  refine ⟨fromFiles (n := 1400) ?_ ?_ ?_,fromFiles (n := 1400) ?_ ?_ ?_,
    fromFiles (n := 1400) ?_ ?_ ?_⟩ <;> decide +kernel

theorem acrossGlobals :
    Obligations acrossFiles (printed ["nana! 5"]) ∧
    Obligations phrase (printed ["aaa ---"]) ∧
    execution acrossFiles.reverse = some (printed ["nana! 5"]) := by
  refine ⟨fromFiles (n := 1400) ?_ ?_ ?_,fromFiles (n := 480) ?_ ?_ ?_,?_⟩ <;>
    decide +kernel

def definitions (rows : String) : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n" ++ rows ++ "\nmain :: proc() { fmt.println(A) }\n")]

theorem unresolvedGlobals :
    (openMain (definitions "A :: B + 1\nB :: A + 1")).isSome = false ∧
    (openMain (definitions "A :: B * 2")).isSome = false ∧
    (openMain (definitions "A :: 2\nA :: 4")).isSome = false ∧
    (openMain (definitions "A :: int\nA :: 4")).isSome = false ∧
    (openMain (definitions "A :: #config(1,3)")).isSome = false ∧
    (openMain (definitions "A :: #config(K,UNBOUND)")).isSome = false ∧
    (openMain (definitions "A :: #unknown(K,1)")).isSome = false ∧
    (openMain (withBody "assert(1)")).isSome = false ∧
    execution (definitions "A :: #config(A,3)") = some (printed ["3"]) ∧
    execution (withBody "assert(true); fmt.println(8)") = some (printed ["8"]) := by
  decide +kernel

-- A request with an override must not accidentally use the default.
theorem flagsOutside :
    let i := input packageChain .build
    let cmd := {i.command with flags := ["-define:STEPS=1"]}
    (reader api requested host {i with command := cmd}).isSome = false := by decide +kernel

end Production.Standard.General.Reference.Surface.Tests
