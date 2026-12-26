import P3GeneralSourceGraph
import P3GeneralSourceBodyCases

namespace Production.Standard.General.Source.Raw.Tests
open Sequence.Fold Packages.Tests Body
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def linkSize (project : Option Universe) (action : ThorShipPlan.Action := .build) := do
  let s ← project
  let (k,rs) ← selectedGraph s {input with command := {cmd with action}}
  guard (closes rs k)
  return (rs.length,(rs.flatMap Routine.calls).length)

def cycle := exampleOf "one :: proc(b:bool) { if b { two(false) } }
two :: proc(b:bool) { one(b) }
main :: proc() { one(true); one(false) }"
#guard linkSize cycle == some (3,4)
#guard linkSize cycle .run == linkSize cycle
#guard linkSize cycle .vet == linkSize cycle
#guard linkSize (exampleOf "main :: proc() { main() }") == some (1,1)

-- A direct edge from a runtime arm needs an elaborated body even
-- when its signature is correct and the arm is not taken.
def unformed (condition : String) := exampleOf ("broken :: proc() -> int { return false }
outer :: proc() { " ++ condition ++ " { broken() } }
main :: proc() { outer() }")
#guard (linkSize (unformed "if false")).isNone
#guard (linkSize (unformed "if true")).isNone
#guard linkSize (unformed "when false") == some (2,1)
#guard (linkSize (unformed "when true")).isNone
#guard (linkSize (exampleOf "bad :: proc() -> int { return true }
main :: proc() { defer bad() }")).isNone

def composite (literal : String) := indexOf
  [⟨"/p","main.thor",ThorFrontResolve.spelling "package main
import c \"calc\"
receive :: proc(x:int) {}
main :: proc() { receive(c.make()) }
"⟩,
   ⟨"/p/calc","math.thor",ThorFrontResolve.spelling "package calc
import a \"../leaf\"
make :: proc() -> int { return a.first(3, 2) }
"⟩,
   ⟨"/p/leaf","base.thor",ThorFrontResolve.spelling ("package leaf
first :: proc(a,b:int) -> int { return " ++ literal ++ " }
")⟩]
#guard linkSize (composite "a") == some (4,3)
#guard (linkSize (composite "true")).isNone
#guard (linkSize (composite "not_found")).isNone
#guard (linkSize (exampleOf "main :: proc(n:int) {}")).isNone
#guard (linkSize (exampleOf "other :: proc() {}")).isNone

end Production.Standard.General.Source.Raw.Tests
