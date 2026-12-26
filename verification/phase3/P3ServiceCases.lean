import P3ServiceProofs
import P3RichCases
import P3PackageTests

namespace Production.Standard.Packages.Services
open PartC Flow
open RequestTests (host)
open Calibration (trial visit single)
open Formatting (lines issue diagnostic)
set_option autoImplicit false
set_option maxRecDepth 75000
set_option maxHeartbeats 120000000

def raw := include_str "fixtures/library/main.thor"
def picks := include_str "fixtures/selections/main.thor"
def output := lines ["1,234,567","6","42","    42","-17","7","-17____","..34,055...",
  "true","length=9"]
def pickOutput := lines ["-123,456","界界界label","90,210"]

-- The final state must be back to the initial heap, in addition to
-- observing each side effect once. Reordering to match formals changes
-- the trace even though the formatted number itself remains unchanged.
theorem worked : trial raw 250 1000 = some output := by decide +kernel
theorem names : trial picks 160 400 = some pickOutput := by decide +kernel

def sample (openings body : String) :=
  "package main\nimport " ++ openings ++ "\nmain :: proc() { " ++ body ++ " }\n"

def saved := sample "f \"thor:format\""
def wrong := saved "x := f.format(\"str\", grouping=true); delete(x)"
theorem denied : diagnostic wrong = some [issue "format-helpers" 58 88] := by decide +kernel

def line (binding body : String) := trial (sample binding body) 80 120
example : line "\"thor:basic\"" "basic.print(12)" = some (lines ["12"]) := by decide +kernel
example : line "_ \"thor:basic\" / print" "print(13)" = some (lines ["13"]) := by decide +kernel
example : line "* \"thor:basic\"" "print := 14; basic.print(print)" =
    some (lines ["14"]) := by decide +kernel
example : line "b \"thor:basic\" / print" "b.print(15); print(16)" =
    some (lines ["15","16"]) := by decide +kernel
example : line "\"thor:basic\" / range" "basic.print(17)" = some (lines ["17"]) :=
  by decide +kernel

-- Missing or unintended imports are not successful proofs. Do not let
-- a typo, alias or name from another source scope choose a library call.
def unavailable := [
  ("\"thor:basic\" / range","print(1)"),
  ("\"thor:basic\" / print, print","print(1)"),
  ("\"thor:basic\" / _parse_int","basic.print(1)"),
  ("_ \"thor:basic\" / print","basic.print(1)"),
  ("b \"thor:basic\"","basic.print(1)"),
  ("* \"thor:basic\"","print := 14; print(13)"),
  ("f \"thor:format\"","x ~:= f.format(4, width=2, width=1)"),
  ("f \"thor:format\"","x ~:= f.format(4, width=2, 1)"),
  ("f \"thor:format\"","x ~:= f.format(4, custom=true)"),
  ("f \"thor:format\"","x ~:= f.format_options(4)"),
  ("f \"thor:format\"","x ~:= f.format_plain(4, grouping=true)")]

example : unavailable.all (fun (imports,body) => (visit (sample imports body)).isNone) = true :=
  by decide +kernel

def importPath (collection : String) : Option String := do
  let i := single raw
  let [e] := i.entries | none
  let c := context host i
  let s ← page {c with roots := [("thor",collection)]} e
  let [a,b] := s.imports | none
  guard (s.services.isEmpty && a.path == collection ++ "/basic")
  return b.path

example : importPath "/custom" = some "/custom/format" := by decide +kernel
example : importPath "/src/runtime" = none := by decide +kernel

-- The two files share a namespace for their procedures but an import
-- in main does not open a name for use in the other file.
def paired (opened : Bool) : Option Program :=
  let first := sample "* \"thor:basic\"" "print(1); report()"
  let i := single first
  let other := "package main\n" ++
    (if opened then "import _ \"thor:basic\" / print\n" else "") ++
    "report :: proc() { print(2) }\n"
  link (context host i) "/p"
    (⟨"/p","helper.thor",ThorFrontResolve.spelling other⟩ :: i.entries) []

example : (paired false).isNone = true := by decide +kernel
example : (paired true >>= fun p => Tests.evaluate p.code) =
    some ⟨lines ["1","2"],.returned [],Literal.initial⟩ := by decide +kernel

def negative := saved "i := -1; x ~:= f.format(42, width=i); _ = x"
example : Stops.trap negative 80 120 "width" = some ([],("/p/main.thor",87,88),0) :=
  by decide +kernel

def stale := sample "f \"thor:format\"\nimport * \"thor:basic\""
  "x := f.format(42); y := x; delete(x); print(y)"
def trace : List Site := [(66,123),(80,92),(75,76),(94,95),(102,111),(113,121)].map
  (fun (a,b) => ("/p/main.thor",a,b))
theorem readAfterRelease : Owned.path stale 60 100 = some trace := by decide +kernel

-- An outstanding owned header is not the same as a bad read.
def leak := sample "f \"thor:format\"\nimport * \"thor:basic\"" "x := f.format(42); print(x)"
example : trial leak 60 100 = none := by decide +kernel
example : Owned.path leak 60 100 = none := by decide +kernel

end Production.Standard.Packages.Services
