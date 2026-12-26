import P3CaptureProofs
import P3PlaceProofs
import P3PackageCases

namespace Production.Standard.Packages.Metadata
open PartC Calls Flow
open Calibration (trial visit diagnoses)
open Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 55000
set_option maxHeartbeats 60000000

def raw := include_str "fixtures/metadata/main.thor"

def lines (line hostLine overrideText : String) : List Effect :=
  ["41","step() + 1","3 + 4","report(1 + 2)",line,"-3 * 4","",overrideText,hostLine].map
    (fun x => .io "stdout" (ThorFrontResolve.spelling (x ++ "\n")))

def out := lines "14" "20" "8"
def extra := substitute raw "cb(3+4)" "cb(3+4, capture(8))"
def named := substitute raw "report(1+2)" "report(1+2, whole = capture(7))"
def wrong := substitute raw "#caller_expression(n)" "#caller_expression"
def moved := "\n" ++ substitute raw "optional(3+4, capture(8))" "optional(3+4)"
def cause (pos stop : Nat) : Cause := ⟨"check","call-site",("/p/main.thor",pos,stop),[]⟩

-- Entry from original bytes, including the earlier reader alternatives,
-- callback alias, one effectful actual, omitted default and required host call.
theorem delivered : trial raw 180 500 = some out := by decide +kernel
example : trial moved 180 500 = some (lines "15" "21" "3 + 4") := by decide +kernel
theorem blocked : diagnoses extra = some [cause 721 731] := by decide +kernel
theorem retargeted : diagnoses wrong = some [cause 686 693] := by decide +kernel
example : diagnoses named = some [cause 738 756] := by decide +kernel

-- Keep the caller's spelling of the alias, parentheses, and unary signs.
def indirect := "package main\nimport \"core:fmt\"\n" ++
  "render :: proc(x: int, whole :> #caller_expression, text :> #caller_expression(x)) {" ++
  "fmt.println(whole); fmt.println(text) }\nmain :: proc() { alias :: render; " ++
  "alias((1+2)*3); alias(1+ -2) }\n"
example : trial indirect 80 180 =
    some (["alias((1 + 2) * 3)", "(1 + 2) * 3", "alias(1 + -2)", "1 + -2"].map
      (fun x => .io "stdout" (ThorFrontResolve.spelling (x ++ "\n")))) := by decide +kernel

-- The two arguments share an ordinary type. Neither a textual name
-- comparison nor ABI compatibility distinguishes the required source.
def second := include_str "fixtures/metadata_target/main.thor"
example : trial second 100 200 = some
    [.io "stdout" (ThorFrontResolve.spelling "(3 + 4) * 5\n"),
     .io "stdout" (ThorFrontResolve.spelling "-6 * 2\n")] := by decide +kernel
example : diagnoses (substitute second "expression(y)" "expression(x)") =
    some [cause 222 226] := by decide +kernel

-- Namespace and capture restrictions precede body execution. These
-- failures are outside this fragment's diagnostic reader.
def pending (s : String) := (visit s).isNone
example : pending (substitute raw "expression(value)" "expression(expr)") := by decide +kernel
example : pending (substitute raw "expr :>" "expr, other :>") := by decide +kernel
example : pending (substitute raw "expr :>" "_ :>") := by decide +kernel
example : pending (substitute raw "main :: proc()" "main :: proc(here :> #caller_location)") :=
  by decide +kernel

end Production.Standard.Packages.Metadata
