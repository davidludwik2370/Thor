import P3ChoiceTests
import P3ChoiceProofs

namespace Production.Standard.Packages.Selected
open PartC Calls Choice
open Calibration (trial refusal visit)
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

def select (text : String) (value := true) : Option (List (List String)) := do
  let [row] := statements (← tokens "test" (spelling text)) | none
  let result ← choose [] (eval [] (text.length+1)) value row
  return result.map fun xs => xs.map Node.text

-- A failed decision never counts as a negative test. An earlier true
-- label in the same arm suppresses later labels as well as later arms.
example : select "#switch \"a\" {case \"a\": x; case \"\\x61\": y; case: z}" =
    none := by decide +kernel
example : select "#switch \"aa\" {case \"a\"*2: x; case \"aa\": y; case: z}" =
    none := by decide +kernel
example : select "#switch \"aa\" {case \"a\": x; case \"a\"*2: y; case: z}" =
    some [["y"]] := by decide +kernel
example : select "#switch 4 {case 4, missing: x; case missing: y; case: z}" =
    some [["x"]] := by decide +kernel
example : select "#switch 4 {case missing, 4: x; case: z}" = none := by decide +kernel
example : select "#switch {case true: x; case bad(): y; case: z}" =
    some [["x"]] := by decide +kernel
example : select "#switch {case bad(): y; case true: x; case: z}" = none := by decide +kernel
example : select "#switch 8 {case: y; case > 4: x; case >= 7: z}" =
    some [["x"]] := by decide +kernel
example : select "#switch 3 {case != 3: x; case 4: y}" false = some [] := by decide +kernel
example : select "#switch 3 {case 3: x}" = none := by decide +kernel
example : select "#switch 3 {case 3: x; case: y; case: z}" = none := by decide +kernel
example : select "#switch 3 {case 3: x; case == 2: y; case: z}" = none := by decide +kernel
example : select "#switch {case < 2: x; case: y}" = none := by decide +kernel
example : select "#switch true {case != false: x; case: y}" =
    some [["x"]] := by decide +kernel
example : select "#switch 2 {case false: x; case: y}" = none := by decide +kernel
example : select "#switch missing {case: x}" = none := by decide +kernel
example : select "#switch 7 {case 0..<7: x; case 7..=7: y; case: z}" =
    some [["y"]] := by decide +kernel
example : select "#switch 7 {case 0..=7: x; case 7: y; case: z}" = none := by decide +kernel
example : select "#switch 7 {case 0..=7, 1..<3: x; case: z}" = none := by decide +kernel
example : select "#switch 7 {case 1..<1: x; case: z}" = none := by decide +kernel
example : select "#switch 7 {case 9..=7: x; case: z}" = none := by decide +kernel
example : select "#switch 7 {case 7: x; case (3+4): y; case: z}" = none := by decide +kernel
example : select "#switch {case true: x; case true: y; case: z}" = none := by decide +kernel
example : select "#switch 8 {case 1: a; case > 4: x; y; case: z}" false =
    some [["x"],["y"]] := by decide +kernel

-- The selector uses mathematical integer constants. Wrapping before
-- comparison would give the opposite result for this first test.
example : select "#switch {case 9223372036854775807 + 1 > 0: x; case: y}" =
    some [["x"]] := by decide +kernel
example : select "#switch -1 {case -2..=0: x; case: y}" =
    some [["x"]] := by decide +kernel
example : select "#switch (1+2*3) {case 7: x; case: z}" =
    some [["x"]] := by decide +kernel

def simple (body : String) (global := "") :=
  "package main\nimport \"core:fmt\"\n" ++ global ++ "\nmain :: proc() {\n" ++ body ++ "\n}\n"

def displays (n : BitVec 64) := some [Blocks.newline n]

example : trial (simple "when true { v := 3 }; fmt.println(v)") 80 80 = displays 3 := by decide +kernel
example : trial (simple "#switch 3 { case 3: v := 4 }; fmt.println(v)") 80 80 =
    displays 4 := by decide +kernel
example : trial (simple "x := 2; x = #switch 4 { case 4: break; case: 8 }; fmt.println(x)") 80 80 =
    displays 2 := by decide +kernel
example : trial (simple "x := 1; #switch 1 { case 2: x = 7 }; fmt.println(x)") 80 80 =
    displays 1 := by decide +kernel
example : trial (simple "x := 2; #switch 3 { case 3: x = 7; x = x + 1; case: x = 0 }; fmt.println(x)") 80 100 =
    displays 8 := by decide +kernel
example : trial (simple "when true { fmt.println(7) } else when bad { missing() }") 80 80 =
    displays 7 := by decide +kernel
example : trial (simple "fmt.println(A)" "when B { A :: 9 } else { A :: 2 }\nB :: true") 80 80 =
    displays 9 := by decide +kernel
example : trial (simple "fmt.println(A)" "when B { A :: 9 } else { A :: 2 }\nwhen true { B :: true }") 80 80 =
    displays 9 := by decide +kernel
example : trial (simple "fmt.println(A)" "A :: #switch B {case 12: C;case: unknown}\nB :: 3*4\nC :: 7") 80 80 =
    displays 7 := by decide +kernel
example : trial (simple "v :: 4; when v > 3 { fmt.println(v) } else { missing() }") 80 80 =
    displays 4 := by decide +kernel
example : trial (simple "fmt.println(choose(4))"
    "choose :: fn(x: int) -> int { #switch 3 {case 3: x+x; case: unavailable} }") 140 140 =
    displays 8 := by decide +kernel
example : trial (simple "fmt.println(5)" "when false { BAD :: unknown }") 80 80 =
    displays 5 := by decide +kernel

-- Delegation is not a diagnostic or a successful execution. A retained
-- runtime branch must still be bound, even under a literal false test.
example : (visit (simple "if false { unknown() }; fmt.println(2)")).isNone := by decide +kernel
example : (visit (simple "when true { unknown() }; fmt.println(2)")).isNone := by decide +kernel
example : (visit (simple "v :> 4; when v > 3 { fmt.println(v) }")).isNone := by decide +kernel
example : (visit (simple "v := #switch 1 {case: break}; fmt.println(v)")).isNone := by decide +kernel
example : (visit (simple "when false { v := 3 }; fmt.println(v)")).isNone := by decide +kernel
example : (visit (simple "fmt.println(2)" "when B { A :: true }\nwhen A { B :: true }")).isNone := by decide +kernel
example : (visit (simple "fmt.println(2)" "X :: Y\nY :: X")).isNone := by decide +kernel
example : (visit (simple "fmt.println(A)" "A :: 2\nwhen true { A :: 3 }")).isNone := by decide +kernel

def writes (keyword : String) := simple ("v :> 4; " ++ keyword ++ " false { v = 5 }; fmt.println(v)")
example : trial (writes "when") 80 80 = displays 4 := by decide +kernel
example : (refusal (writes "if") 80).map (·.rule) = some "binding-immutable" := by decide +kernel

-- Re-resolve the actual declaration in the imported file. Changing a
-- transitive constant can change the selected body without any change
-- in the consuming file. Re-export and missing-key cases must delegate.
def withLevel := Tests.arithmetic ++ "\nLEVEL :: 2 * 3\n"
def selector (key : String) := Tests.substitute Tests.raw "bump(answer(5))"
  ("bump(#switch " ++ key ++ " { case 6: answer(5); case: 0 })")
def bare := Tests.substitute (selector "LEVEL") "answer, twice" "answer, twice, LEVEL"
example : Tests.edit (selector "calc.LEVEL") [] withLevel = Calls.Tests.prints 21 := by decide +kernel
example : Tests.edit (selector "calc.LEVEL") [] (Tests.substitute withLevel "2 * 3" "2 * 4") =
    Calls.Tests.prints 9 := by decide +kernel
example : Tests.edit bare [] withLevel = Calls.Tests.prints 21 := by decide +kernel
example : Tests.edit (selector "LEVEL") [] withLevel = none := by decide +kernel
example : Tests.edit (selector "calc.LEVEL") = none := by decide +kernel
example : Tests.edit (selector "leaf.LEVEL") [] withLevel = none := by decide +kernel
example : Tests.edit (selector "calc.LEVEL") [] (withLevel ++ "LEVEL :: 5\n") = none := by decide +kernel

end Production.Standard.Packages.Selected
