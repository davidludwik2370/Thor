import P3PermissionTests
import P3OwnerCases

namespace Production.Standard.Packages.Permissions
open Calibration (trial refusal visit)
open Tests (substitute)
open Owned (fault)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def plain (s : String) := substitute s "#mut " ""
def tagged (s : String) := substitute s "#ro src, #mut dst" "#mut src, dst"
def both (s : String) := substitute s "proxy(a, b)" "proxy(b, b)"
def noWrite (s : String) := substitute s "dst[0] = src[0] + 3" ""

example : trial (plain raw) 40 200 = some out := by decide +kernel
example : trial (both (tagged raw)) 40 200 = some out := by decide +kernel
example : fault (tagged raw) =
    some ("binding-slice",(249,250),[(193,194),(153,160),(56,59)]) := by decide +kernel
example : fault (substitute (plain raw) "proxy(a, b)" "proxy(a, a)") =
    some ("binding-slice",(251,252),[(192,193),(161,166),(78,84)]) := by decide +kernel
example : fault (substitute (plain active) "proxy(b, a)" "proxy(b, a[:])") =
    some ("binding-slice",(251,255),[(192,193),(161,166),(78,84)]) := by decide +kernel
example : fault (substitute raw "#mut " "#ro ") =
    some ("binding-slice",(82,88),[(64,67)]) := by decide +kernel
example : fault (noWrite active) =
    some ("binding-slice",(237,238),[(178,179),(147,152),(65,68)]) := by decide +kernel
example : trial (plain (noWrite active)) 40 200 = some [Blocks.newline 0] := by decide +kernel
example : fault (substitute active "proxy(b, a)" "proxy(b, #runtime(a))") =
    some ("binding-slice",(256,267),[(197,198),(166,171),(83,89)]) := by decide +kernel

def program (methods call : String) (access := "~:>") :=
  "package main\nimport \"core:fmt\"\n" ++ methods ++ "\nmain :: proc() {\n    row " ++
  access ++ " make([]int, 2)\n    " ++ call ++ "\n    fmt.println(row[0])\n}\n"
def direct (body : String) (param := "xs") (call := "a(row[:])") (access := "~:>") :=
  program ("a :: proc(" ++ param ++ ": []int) { " ++ body ++ " }") call access

example : fault (direct "xs[0] = 7" "#mut xs") =
    some ("binding-slice",(121,127),[(92,95),(46,48)]) := by decide +kernel
example : fault (direct "xs[0] = 7") =
    some ("binding-slice",(116,122),[(87,90),(54,59)]) := by decide +kernel
example : fault (direct "alias := xs") =
    some ("binding-slice",(118,124),[(89,92),(54,59)]) := by decide +kernel
example : fault (direct "v := xs; v[0] = 3") =
    some ("binding-slice",(124,130),[(95,98),(63,67)]) := by decide +kernel
example : fault (direct "alias :> xs; alias[0] = 2" "#ro xs" "a(row)" "~:=") =
    some ("binding-slice",(71,79),[(45,47),(58,63)]) := by decide +kernel
example : trial (direct "v := make([]int, 2); v[0] = 3; delete(v)") 40 200 =
    some [Blocks.newline 0] := by decide +kernel

-- Inactive syntax is absent. Runtime control flow still has to typecheck.
example : fault (direct "if false { xs[0] = 7 }") =
    some ("binding-slice",(129,135),[(100,103),(65,70)]) := by decide +kernel
example : fault (direct "for false { xs[0] = 7 }") =
    some ("binding-slice",(130,136),[(101,104),(66,71)]) := by decide +kernel
example : fault (direct "when true { xs[0] = 7 }") =
    some ("binding-slice",(130,136),[(101,104),(66,71)]) := by decide +kernel
example : trial (direct "when false { xs[0] = 7 }") 40 200 =
    some [Blocks.newline 0] := by decide +kernel
example : fault (direct "xs[0] = 7" "xs" "a(#runtime(row[:]))") =
    some ("binding-slice",(116,132),[(87,90),(54,59)]) := by decide +kernel
example : trial (direct "fmt.println(xs[0])" "xs" "a(#runtime(row[:]))") 40 200 =
    some [Blocks.newline 0,Blocks.newline 0] := by decide +kernel

def recursive := program ("a :: proc(xs: []int, n: int) { if n > 0 { b(xs[:], n - 1) } }\n" ++
  "b :: proc(ys: []int, n: int) { if n > 0 { a(ys, n - 1) } else { ys[0] = 9 } }") "a(row, 1)"
example : fault recursive =
    some ("binding-slice",(221,224),[(192,195),(75,80),(157,162)]) := by decide +kernel
example : trial (substitute recursive "ys[0] = 9" "fmt.println(ys[0])") 40 200 =
    some [Blocks.newline 0,Blocks.newline 0] := by decide +kernel
example : trial (substitute recursive "~:>" "~:=") 40 200 =
    some [Blocks.newline 9] := by decide +kernel
example : fault (program "a :: proc(#mut xs: []int, n: $T) { xs[0] = 7 }" "a(row, 8)") =
    some ("binding-slice",(128,131),[(99,102),(46,48)]) := by decide +kernel

-- A malformed or unsupported declaration cannot bypass the reader.
example : (visit (direct "" "#ro #mut xs")).isNone := by decide +kernel
example : (visit (direct "" "#other xs")).isNone := by decide +kernel
example : (visit (substitute raw "dst: []int" "dst: int")).isNone := by decide +kernel

end Production.Standard.Packages.Permissions
