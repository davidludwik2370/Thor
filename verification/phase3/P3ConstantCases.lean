import P3ConstantProofs
import P3CalibrationCases
import P3DefinitionCases

namespace Production.Standard.Packages.Sequences
open PartC Flow
open ThorFrontResolve (spelling)
open Calibration (visit trial)
open Reviewed.Coverage.Tests (exampleFile repeatText)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 95000000

def raw := include_str "fixtures/constant_sequences/main.thor"

def lines (values : List String) : List Effect :=
  values.map fun s => .io "stdout" (spelling s ++ [10])

def output := lines ["xyxy","βββ","6","2","4","h\\ih\\i","y","z","[\"aaa\", \"xyxy\"]",
  "[1, 2]","[1, 2]","[0, 1]","[[1, 2], [3, 4]]","[0, 0, 0, 2, 0]","[1, 2, 3]",
  "[true, false]","2","[3]","[1, 2, 3]","[1, 2, 3]","2"]

theorem ok : trial raw 120 220 = some output := by decide +kernel

theorem first : trial repeatText 10 25 = some (lines ["ababab"]) := by decide +kernel
theorem second : trial Reviewed.Coverage.Tests.concat 10 25 = some (lines ["[1, 2, 3, 4]"]) :=
  by decide +kernel

def causes (s : String) : Option (List Cause) :=
  (visit s).map fun g => g.code.flatMap fun f => f.2.errors
def issue (key : String) (lo hi : Nat) : Cause :=
  ⟨"check",key,("/p/main.thor",lo,hi),[]⟩

def negative := exampleFile "fmt.println(\"ab\" * -1)"
def mixed := exampleFile "fmt.println([1] ++ []int{2})"
theorem sign : causes negative = some [issue "expr-repeat" 64 73] := by decide +kernel
theorem kind : causes mixed = some [issue "expr-concat" 71 79] := by decide +kernel

example : causes (exampleFile "fmt.println(\"ab\" * 8388609)") =
    some [issue "expr-repeat" 64 78] := by decide +kernel
example : causes (exampleFile "fmt.println(8388609 * \"é\")") =
    some [issue "expr-repeat" 64 78] := by decide +kernel
example : causes (exampleFile "n := 2; fmt.println(\"ab\" * n)") =
    some [issue "expr-repeat" 72 80] := by decide +kernel
example : causes (exampleFile "n :> 2; fmt.println(n * \"a\")") =
    some [issue "expr-repeat" 72 79] := by decide +kernel
example : causes (exampleFile "x := \"ab\"; fmt.println(2 * x)") =
    some [issue "expr-repeat" 75 80] := by decide +kernel
example : causes (exampleFile "fmt.println([] ++ [])") =
    some [issue "expr-concat" 64 66] := by decide +kernel
example : causes (exampleFile "fmt.println([1]int{2} ++ [1]i8{1})") =
    some [issue "expr-concat" 77 85] := by decide +kernel

example : causes (exampleFile "fmt.println([1] ++ [2] ++ []int{3})") =
    some [issue "expr-concat" 78 86] := by decide +kernel
example : causes (exampleFile "fmt.println([1]int{1} ++ ([1]int{2} ++ [1]i8{3}))") =
    some [issue "expr-concat" 91 99] := by decide +kernel
example : causes (exampleFile "fmt.println([] ++ [] ++ [])") =
    some [issue "expr-concat" 64 66] := by decide +kernel

section
open Constants
-- Check acceptance at the inclusive byte limit without materializing
-- a 16 MiB constant in the kernel.
example : repeatable ⟨[195,169],none⟩ 8388608 = true := by decide +kernel
example : times ⟨[195,169],none⟩ 8388609 = none := by decide +kernel
example : times ⟨[],none⟩ (-1) = none := by decide +kernel
example : times ⟨[255],some "Label"⟩ 0 = some ⟨[],some "Label"⟩ := by decide +kernel
example : literal "\"\\xFF\\377\\n\\u00ff\"" = some ⟨[255,255,10,195,191],none⟩ :=
  by decide +kernel
example : literal "\"\\400\"" = none := by decide +kernel
example : literal "\"\\ud800\"" = some ⟨[239,191,189],none⟩ := by decide +kernel
example : literal "\"\\U0000Dfff\"" = some ⟨[239,191,189],none⟩ := by decide +kernel
example : literal "\"\\uD7FF\\uE000\"" = some ⟨[237,159,191,238,128,128],none⟩ :=
  by decide +kernel
-- An ordinary Odin string does not combine JSON-style surrogate pairs.
example : literal "\"\\uD83D\\uDE80\"" = some ⟨[239,191,189,239,191,189],none⟩ :=
  by decide +kernel
example : literal "\"\\U0010FFFF\"" = some ⟨[244,143,191,191],none⟩ := by decide +kernel
example : (literal "\"\\uD800\"").bind (times · 2) =
    some ⟨[239,191,189,239,191,189],none⟩ := by decide +kernel
example : literal "\"\\U00110000\"" = none := by decide +kernel
example : literal "\"\\12\"" = none := by decide +kernel
example : literal "\"\\xzz\"" = none := by decide +kernel

def here : Site := ("main.thor",0,7)
def row (n : Int) (k : String) (flex : Bool) : Sequence := ⟨.array,.number k,[.num n],flex⟩
example : concat here (row 127 "int" true) (row 5 "i8" false) =
    some ⟨.array,.number "i8",[.num 127,.num 5],false⟩ := by decide +kernel
example : concat here (row 128 "int" true) (row 5 "i8" false) = none := by decide +kernel
example : concat here (row 5 "u8" false) (row (-1) "int" true) = none := by decide +kernel
example : concat here (row 5 "u8" false) (row 1 "int" false) = none := by decide +kernel
example : Choice.declare (.sequence (row 5 "int" true)) =
    some (.sequence (row 5 "int" false)) := by decide +kernel
example : outer here (.slice "A" here) (.slice "B" here) = none := by decide +kernel
example : outer here (.slice "A" ("a",0,1)) (.slice "A" ("b",4,8)) =
    some (.slice "A" here) := by decide +kernel

def view (p : Site) : Sequence := ⟨.slice none p,.number "int",[.num 1],false⟩
def nested (p : Site) : Sequence := ⟨.array,(view p).type,[(view p).cell],false⟩
example : (concat here (nested ("a",0,1)) (nested ("b",0,1))).map Sequence.content =
    some [.borrowed ("a",0,1) (.cons (.num 1) .empty),
          .borrowed ("b",0,1) (.cons (.num 1) .empty)] := by decide +kernel
end

end Production.Standard.Packages.Sequences
