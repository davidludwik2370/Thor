import P3GeneralSourceOperandCases
import P3GeneralSourceLocalCases

namespace Production.Standard.General.Source.Raw.Tests
open Equations Resolved.Core
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

def cmd : Argv.Command := ⟨.build,".",[],[],[]⟩

def planned (expr : String) (want : Wiring.Pack := []) := do
  let s ← exampleOf ("value :: proc(n:int) -> int { return n }
pair :: proc() -> (int,int) { return 0, 1 }
use :: proc(a,b:int) {}
main :: proc() { " ++ expr ++ " }")
  let c ← Local.atUse s "/p/s.thor" [3,1,1,0,0]
  let x ← Local.operand s "/p/s.thor" [3,1,1,0,0]
  let out ← Operand.plan (files := s.files.map Prod.fst) (cmd := cmd) [] x (site c.unit c.term,want)
  return out.val

def labels (x : Layout (Layout.Activation Item) Item) : List Nat → Option (Nat × Nat) :=
  fun path => do
    let .node o types _ _ ← x.locate path
    return (o.atSource.2.1,types.length)

#guard (planned "use(value(1),value(2))").isSome
#guard (planned "use(a=value(3),b=2)").isSome
#guard ((planned "use(pair())").bind (labels · [0])).map Prod.snd == some 2
#guard ((planned "use(pair())").bind (labels · [1])).isNone
#guard ((planned "use(value(1),2)").bind (labels · [0,0])).isSome
#guard ((planned "use(value(1),2)").bind (labels · [0,1])).isNone
#guard (planned "use(value(true),2)").isNone
#guard (planned "use(1,2)" [(.native "int",.value)]).isNone
#guard (planned "value(1)" [(.native "bool",.value)]).isNone
#guard (planned "value(1)" [(.native "int",.value)]).isSome

def cb (mode : Calls.Permission) (k : String) : Ground :=
  .callable true "odin" [⟨.slice (.native k),mode,none,false⟩]
    [.aggregate "pair" [("x",.fixed 4 (.native "int"))]]
#guard cb .readOnly "int" == cb .readOnly "int"
#guard cb .readOnly "int" != cb .writable "int"
#guard cb .readOnly "int" != cb .readOnly "string"

end Production.Standard.General.Source.Raw.Tests
