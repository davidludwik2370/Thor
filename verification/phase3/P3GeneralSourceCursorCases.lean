import P3GeneralSourceLookup
import P3GeneralSourceInputCases

namespace Production.Standard.General.Source.Raw.Tests
open Sequence.Fold
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 20000

def noAnswer : Catalog.Answers := fun _ => none
def ordinary : Selection := ⟨[],noAnswer,noAnswer,noAnswer⟩

def exampleOf (source : String) :=
  variants [("s.thor", "package main\n" ++ source ++ "\n")]

def find (s : Option Universe) (indices : List Nat) (sel := ordinary) :=
  (s.bind fun v => identify v sel "/p/s.thor" indices).map fun d => (d.name,d.site.2.1)

def sample := exampleOf "x :: 3\nf :: proc(p: int) -> (r: int) {
  x, y := x, p
  defer use(x)
  { z := x
    x :: 42 }
  r = x
  return
}"

-- Both RHS occurrences precede the entire variable group. The body
-- of the defer sees the local. The nested block hoists only its own x.
#guard find sample [1,1,1,0,2] == some ("x",13)
#guard find sample [1,1,1,0,3] == some ("p",30)
#guard find sample [1,1,1,1,0,0,1] == some ("x",54)
#guard find sample [1,1,1,2,0,1] == some ("x",97)
#guard find sample [1,1,1,3,0] == some ("r",42)
#guard find sample [1,1,1,3,1] == some ("x",54)
#guard (find sample [1,1,1,0,0]).isNone

def branch := exampleOf "x :: 1\nf :: proc() {
  when x == 1 { x :: 7 } else { use(x) }
  use(x)
}"
def loop := exampleOf "x :: 5\nf :: proc() {
  for x in 0..<x { use(x) }
  use(x)
}"
def selected : Selection := ⟨[],noAnswer,fun _ => some true,fun _ => some false⟩
-- Collection used the outer x. The resulting constant is visible
-- on the second pass, which takes the other arm.
#guard find branch [1,1,1,0,0,0] selected == some ("x",50)
#guard find branch [1,1,1,2,0,1] selected == some ("x",50)
#guard find branch [1,1,1,3,0,1] selected == some ("x",50)
#guard (find branch [1,1,1,2,0,1]).isNone
#guard (find branch [1,1,1,0,1,0,1] selected).isNone

#guard find loop [1,1,1,0,1,1] == some ("x",13)
#guard find loop [1,1,1,0,2,0,0,1] == some ("x",40)
#guard find loop [1,1,1,1,0,1] == some ("x",13)

def originalName (file : String) (indices : List Nat) :=
  (index.bind fun v => identify v ordinary file indices).map (·.site)
#guard originalName "/p/main.thor" [3,1,1,0,0,1,0,1,0] == some ("/p/calc/math.thor",90,95)
#guard originalName "/p/main.thor" [3,1,1,0,0,1,1,0] == some ("/p/calc/math.thor",90,95)
#guard originalName "/p/calc/math.thor" [1,1,1,0,0,1,0] == some ("/p/leaf/base.thor",14,18)
#guard (originalName "/p/main.thor" [3,1,1,0,0,1,0,1,0,1]).isNone

end Production.Standard.General.Source.Raw.Tests
