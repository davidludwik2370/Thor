import P3FinalFiles
import P3PackageTests

namespace Production.Standard.Final.Files.Controls
open General General.Source Packages.Tests RequestTests
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def one (s : String) (name := "main.thor") : ThorFrontDiscovery.Entry :=
  ⟨"/p",name,spelling s⟩

def img : ThorFrontDiscovery.Image := ⟨[],[],[("thor","/src/runtime")],"linux","amd64",false⟩

def faults (src : String) (x := ask .build) :=
  (inFile host x input img (one src)).map fun c => (c.rule,c.location)

def main := "package main\nmain :: proc() {}\n"
def missing := "package main\nimport \"gone\"\nmain :: proc() {}\n"
#guard faults main == []
#guard faults "package main\nmain :: proc(){ x := \"}\" /* ] */ }\n" == []
#guard faults "package main\nmain :: proc(){ x := f\"{3}\" }\n" == []
#guard faults "package main\nmain :: proc(){]\n" == [("delimiter","/p/main.thor",28,29)]
#guard faults "package main\nmain :: proc(){\n" == [("delimiter","/p/main.thor",27,28)]
#guard faults "#+ignore\npackage main\nmain :: proc(){]\n" == []
private def absent (text : String) (a b : Nat) :=
  faults ("package main\n" ++ text) == [("missing-operand","/p/main.thor",a,b)]
#guard absent "main :: proc(){ x := }" 34 35
#guard absent "main :: proc(){ x: int = /* ... */ }" 48 49
#guard absent "main :: proc(){ x := 1; x += }" 42 43
#guard absent "main :: proc(){ 1 + }" 33 34
#guard absent "main :: proc(){ x := ; }" 34 35
#guard absent "main :: proc(){ a := f(2 + ) }" 40 41
#guard faults "package main\nmain :: proc(){ @ }" ==
  [("missing-attribute","/p/main.thor",31,32)]
#guard absent "v :>" 16 17
#guard absent "v ::" 16 17
#guard faults "package main\nmain :: proc(){ x :=\n42 }" == []
#guard faults "package main\nmain :: proc(){ s := \"x := }\"; /* v :: */ }" == []
#guard faults "package main\nmain :: proc(){ switch { case: } }" == []
#guard faults "package main\nmain :: proc(){ x := a[:] }" == []
#guard faults "#+ignore\npackage main\nmain :: proc(){ x := }" == []
#guard faults "package main\nmain :: proc(){ x := ] }" ==
  [("delimiter","/p/main.thor",34,35)]
#guard faults "package 1\n" != []
#guard faults "oops\n" == [("package","/p/main.thor",0,5)]
private def inside (src : String) := faults ("package main\nmain :: proc(){ " ++ src ++ " }")
#guard inside "x y" == [("missing-separator","/p/main.thor",31,32)]
#guard inside "x /*ok*/ y" == [("missing-separator","/p/main.thor",38,39)]
#guard inside "x := 1 2" == [("missing-separator","/p/main.thor",36,37)]
#guard inside "p(a b)" == [("missing-separator","/p/main.thor",33,34)]
#guard inside "p(1, a b)" == [("missing-separator","/p/main.thor",36,37)]
#guard inside "if true { x y }" == [("missing-separator","/p/main.thor",41,42)]
#guard inside "return x y" == [("missing-separator","/p/main.thor",38,39)]
#guard inside "x := a + b c" == [("missing-separator","/p/main.thor",40,41)]
#guard ["%%=", "&~=", "||=", "&&=", "**="].all fun op =>
  (inside ("x " ++ op)).map Prod.fst == ["missing-operand"]
#guard inside "x := y; z := x" == []
#guard inside "p(a, b)" == []
#guard inside "p(a)\np(b)" == []
#guard inside "if ok { p(x) }" == []
#guard inside "x := a or_else b" == []
#guard inside "x := a + b" == []
#guard inside "y := \"x y\"" == []
#guard (faults missing).map Prod.fst == ["missing-package"]
private def asOdin (s : String) :=
  (inFile host (ask .build) input img (one s "main.odin")).map Cause.rule
private def fixed := "package main\nmain :: proc(){ x :> 1 }"
#guard faults fixed == []
#guard asOdin fixed == ["program-odin"]
#guard asOdin (fixed.replace ":>" ":=") == []
#guard asOdin missing == ["missing-package"]
#guard (faults (missing.replace "{}" "{ x :> 1 }")).map Prod.fst == ["missing-package"]
#guard (faults (missing.replace "{}" "{ x := f\"{1}\" }")).map Prod.fst == ["missing-package"]
#guard faults missing ⟨"/p",["build"],[],[],fun _ => none⟩ == []
#guard (faults (missing.replace "gone" "absent:path")).map Prod.fst == ["names-import"]
#guard faults (missing.replace "gone" "core:fmt") == []
#guard faults (missing.replace "gone" "calc") == []

def pages := Raw.parse img [one main, one "package main /*odin-bounds*/\n" "b.thor",
    one "package main\n" "native.odin", one "#+ignore\npackage main\n" "z.thor"]
#guard (pages.bind (dialect · "/p/main.thor")) == some .thor
#guard (pages.bind (dialect · "/p/b.thor")) == some .migrated
#guard (pages.bind (dialect · "/p/native.odin")) == some .odin
#guard (pages.bind (dialect · "/p/z.thor")) == none
#guard (pages.bind conflict).isNone
#guard ((Raw.parse img [one main,one "package other\n" "b.thor"]).bind conflict).map
  (·.location) == some ("/p/b.thor",8,13)

end Production.Standard.Final.Files.Controls
