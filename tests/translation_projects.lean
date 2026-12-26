import ThorProjectProgram

/- Fixed witnesses for the production mistakes and incorrect transformations.
   Keep the expected origins literal so rewriting both models cannot hide drift. -/
namespace ProjectTests
open ThorProjectConfig ThorProjectChoice ThorProjectPaths ThorProjectUnits
open ThorProjectScope ThorProjectGraph ThorProjectBindings ThorProjectLink

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
def cfg : Config := ⟨"linux","amd64","app",false,[]⟩
def wrong : Test := .config "x" (.flag false) (.number 1)
def pick : Test := .config "x" (.flag false) (.flag true)
def arm (t : Test) : Tree Nat := .branch t (.rows [4]) (.rows [5])
def marked (t : Test) : Tree Nat :=
  .seq (.rows [0]) (.branch t (.rows [1]) (.branch (.os "linux") (arm pick) (arm wrong)))

example : scan cfg (flatten (marked (.literal false))) = some [0,5] := by decide +kernel
example : scan cfg (flatten (arm wrong)) = none := by decide +kernel
example : scan cfg (flatten (.branch wrong (.rows ([] : List Nat)) (.rows []))) = none := by decide +kernel
example : eval cfg (.both (.literal false) wrong) = some false := by decide +kernel
example : eval cfg (.either (.literal true) wrong) = some true := by decide +kernel
example : eval cfg (.both (.literal true) wrong) = none := by decide +kernel
example : eval {cfg with defines := [("x",.flag false),("x",.flag true)]} pick = some true := by decide +kernel
example : eval {cfg with defines := [("x",.number 3)]} pick = none := by decide +kernel
example : eval {cfg with defines := [("x",.text "v")]} (.config "x" (.text "d") (.text "v")) = some true := by decide +kernel

def lib : Dir := ["lib"]
def app : Dir := ["app"]
def root : Roots := [("sdk",["src","root"])]
def address : Address := ⟨some "sdk",[.up,.down "io",.here]⟩
def std : Import := {address}
example : qualify root app std = some ⟨["src","io"],some "io",.qualified⟩ := by decide +kernel
example : qualify root app {std with alias := some "_",opened := .names ["f"]} =
    some ⟨["src","io"],none,.names ["f"]⟩ := by decide +kernel
example : qualify root app {std with alias := some "s",opened := .wildcard} = none := by decide +kernel
example : resolve [] app address = none := by decide +kernel
example : resolve [] app ⟨none,[.up,.up]⟩ = none := by decide +kernel
example : resolve [] app ⟨none,[.down "sub",.up,.here]⟩ = some app := by decide +kernel

def item (n : String) (k : Nat) (v : Option Privacy := none) : Decl :=
  {name := n,pos := k,meaning := .natural k,privacy := v}
def path (n : String) (o : Opened := .wildcard) : Import :=
  {address := ⟨none,[.up,.down n]⟩,opened := o}
def top : File := {id := 1,dir := app,packageName := "main",imports := [path "lib"]}
def dep : File :=
  {id := 2,dir := lib,packageName := "declared",
   items := .seq (.rows [item "x" 7,item "priv" 8 (.some .packageOnly)])
     (.branch pick (.rows [item "y" 9]) (.rows [item "z" 10]))}
def priv : File :=
  {id := 3,dir := lib,packageName := "declared",privacy := .fileOnly,
   items := .rows [item "x" 1,item "wide" 2 (some .packageOnly)]}
def bad : File := {id := 9,dir := ["bad"],packageName := "bad",imports := [path "missing"]}
def ps := load cfg [] [top,dep,priv,bad]
def caller := compileFile cfg [] top
def value (p : Packet) (q : Option String) (n : String) :=
  (fetch ps p [] ⟨q,n⟩).map fun z => (z.1.1.file,z.1.2)
def valid (fs : List File) := (project cfg [] fs app).isSome
example : (emit ps lib).reserved = ["x","y","z"] := by decide +kernel
example : names (emit ps lib).values = ["x","z"] := by decide +kernel
example : names (emit ps app).values = [] := by decide +kernel
example : value caller none "x" = some (2,7) := by decide +kernel
example : value caller (some "lib") "x" = some (2,7) := by decide +kernel
example : value caller (some "declared") "x" = none := by decide +kernel
example : value caller none "priv" = none := by decide +kernel
example : value caller none "wide" = none := by decide +kernel
example : value (compileFile cfg [] priv) none "x" = some (3,1) := by decide +kernel
example : value (compileFile cfg [] dep) none "wide" = some (3,2) := by decide +kernel
example : value caller none "y" = none := by decide +kernel
example : value caller none "z" ≠ some (2,9) := by decide +kernel
example : valid [top,dep,priv,bad] = true := by decide +kernel
example : valid [top] = false := by decide +kernel
example : valid [top,{dep with header := {testOnly := true}}] = false := by decide +kernel
example : valid [top,dep,{priv with id := 1}] = false := by decide +kernel
example : valid [top,dep,{priv with packageName := "other"}] = false := by decide +kernel
example : valid [top,dep,{priv with privacy := .world}] = false := by decide +kernel
example : valid [top,{dep with imports := [path "app"]}] = false := by decide +kernel
example : valid [top,{dep with imports := [path "lib"]}] = false := by decide +kernel
example : valid [top,{dep with imports := [path "bad"]},bad] = false := by decide +kernel
example : valid [{top with items := .rows [item "y" 1]},dep] = false := by decide +kernel
example : valid [{top with imports := [path "lib" (.names ["x","y"])]},dep] = false := by decide +kernel
example : valid [{top with imports := [path "lib" (.names ["priv"])]},dep] = false := by decide +kernel
example : valid [{top with imports := [path "lib" (.names ["x","x"])]},dep] = false := by decide +kernel
example : valid [{top with imports := [path "lib" (.names ["x","z"])]},dep] = true := by decide +kernel
example : valid [top,{dep with items := .branch wrong (.rows []) (.rows [])}] = false := by decide +kernel
example : valid [top,dep,{bad with dir := app,header := {ignored := true}}] = true := by decide +kernel
def diamond : Graph := [(app,[["a"],["b"]]),(["a"],[lib]),(["b"],[lib]),(lib,[])]
example : (closure diamond app).length = 4 := by decide +kernel
example : (closure diamond app).contains lib = true := by decide +kernel
example : cyclic diamond app = false := by decide +kernel
example : cyclic ((lib,[app])::diamond) app = true := by decide +kernel

-- Probe membership, unqualified and qualified use independently. Keep
-- the public name reserved when only the inactive arm contains it.
def ports (vis : Privacy) (active : Bool) (how : Opened) (alias : Option String) :=
  let other := {dep with
    privacy := vis
    items := .branch (.literal active) (.rows [item "x" 7]) (.rows [])}
  let importer := {top with imports := [{(path "lib" how) with alias := alias}]}
  let table := load cfg [] [importer,other]
  let u := compileFile cfg [] importer
  let has := fun q => (fetch table u [] ⟨q,"x"⟩).isSome
  [u.valid && check (emit table) u, (reserved (emit table) u).contains "x",
    has none, has (some "lib"),has (some "custom"),has (some "_")]

end ProjectTests
