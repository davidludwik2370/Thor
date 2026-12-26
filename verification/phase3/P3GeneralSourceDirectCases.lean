import P3GeneralSourceDirect
import P3GeneralSourceTypeCases

namespace Production.Standard.General.Source.Raw.Tests
open Sequence.Fold
set_option autoImplicit false
set_option maxRecDepth 20000

def direct (args : String) (widths : List Nat) := do
  let s ← exampleOf ("f :: proc(x,y:int) {}\nmain :: proc() { f(" ++ args ++ ") }")
  Direct.atPath s ordinary "/p/s.thor" [1,1,1,0,0] widths

def placement (args : String) (widths : List Nat) :=
  (direct args widths).map Direct.slots

#guard placement "y=2,x=1" [1,1] == some [[1],[0]]
#guard placement "1,2" [1,1] == some [[0],[1]]
#guard placement "pair()" [2] == some [[0,1]]
#guard placement "1,y=2" [1,1] == some [[0],[1]]
#guard (placement "pair()" [1]).isNone
#guard (placement "x=pair()" [2]).isNone
#guard (placement "x=1,x=2" [1,1]).isNone
#guard (placement "x=1,2" [1,1]).isNone
#guard (placement "1,x=2" [1,1]).isNone
#guard (placement "x=1,z=2" [1,1]).isNone
#guard (placement "..xs" [2]).isNone
#guard (placement "a, b" [2]).isNone
#guard (placement "a, b" [0,2]).isNone

def argumentOrder := do
  let c ← direct "y=2,x=1" [1,1]
  let s ← exampleOf "f :: proc(x,y:int) {}\nmain :: proc() { f(y=2,x=1) }"
  let [page] := s.files | none
  let written ← c.written.mapM fun (row : PartC.Site × List Nat) =>
    ThorFrontLex.decode (ThorIndexRoute.field page.1.file.raw row.1.2)
  return (written,← Application.reorder c.slots [ ["2"],["1"] ] c.head.inputs.length [])
#guard argumentOrder == some (["2","1"],["1","2"])

def moduleCall (indices : List Nat) :=
  (index.bind fun s => Direct.atPath s ordinary "/p/main.thor" indices [1]).map
    (·.head.key.1)
#guard moduleCall [3,1,1,0,0,1,0,1] == some ("/p/calc/math.thor",90,95)
#guard moduleCall [3,1,1,0,0,1,1] == some ("/p/calc/math.thor",90,95)

-- A local value named f shadows the same-named top-level procedure.
-- Callback analysis must decide this call. Direct lookup may not.
def shadowCall := do
  let s ← exampleOf "f :: proc() {}\nmain :: proc() { f := target; f() }"
  let target ← identify s ordinary "/p/s.thor" [1,1,1,1,0,0]
  let result := Direct.atPath s ordinary "/p/s.thor" [1,1,1,1,0] []
  return (target.site.2.1,result.isNone)
#guard shadowCall == some (45,true)

end Production.Standard.General.Source.Raw.Tests
