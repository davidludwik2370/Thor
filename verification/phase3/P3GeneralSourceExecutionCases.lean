import P3GeneralSourceOperatorCases
import P3FlowChecks

/- Test observations at the call boundary. Use the actual generated
   table and the existing abstract machine. The step count bounds each
   test witness only and plays no part in the source definitions. -/
namespace Production.Standard.General.Source.Raw.Tests
open PartC Body Resolved.Core Control
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 26000

def observeCall (s : Option Universe) (name : String) (args : List Item)
    (file := "/p/s.thor") : Option (List Value) := do
  let src ← s
  let a := Question.answers (← Question.solve src)
  let p ← lookup (some src) file name none a
  let k := (p,[])
  let graph ← assembleAt src a cmd k
  let project : Control.Project Item := {executableBody graph k with
    entry := fun _ => some (.call k p args)
    encode := fun vs => (vs.mapM fun (x : Item) => do
      let .data d := x | none
      Calls.encode d).getD [⟨"unsupported test result",[],[]⟩]}
  let state ← Flow.enter project.machine (Flow.initial [] [])
  let .returned vs := (← Flow.finish 900 state).result | none
  return vs

def intArg (x : Nat) : Item := .data (.number (BitVec.ofNat 64 x))
def words (xs : List Nat) : Option (List Value) :=
  some (xs.map (fun x => Pilot.encode (BitVec.ofNat 64 x)))

#guard observeCall factorial "fact" [intArg 5] == words [120]
#guard observeCall factorial "fact" [intArg 0] == words [1]
#guard (observeCall factorial "fact" []).isNone
#guard observeCall (composite "b") "make" [] "/p/calc/math.thor" == words [2]

def positions := exampleOf "sub :: proc(x, y:int) -> int { return x - y }
pair :: proc(x:int) -> (int,int) { return x+1,x*2 }
f :: proc(n:int) -> (int,int) { return pair(sub(y=2,x=n)) }"
#guard observeCall positions "f" [intArg 10] == words [9,16]

def selective := exampleOf "spin :: proc() -> bool { return spin() }
f :: proc(x:int) -> int {
  if x == 0 || false && spin() { return 1 }
  return x+1
}"
#guard observeCall selective "f" [intArg 0] == words [1]
#guard observeCall selective "f" [intArg 5] == words [6]
#guard observeCall (exampleOf "quad :: fn(x:int) -> int { 4*x }") "quad" [intArg 9] == words [36]
#guard observeCall (exampleOf "f :: proc(x:int) -> int {
  n :: 20
  when n == 20 { return x * n } else { return missing() }
}") "f" [intArg 2] == words [40]
#guard observeCall (exampleOf "f :: proc(x:int) -> int { return x == 0 ? 1 : 3*x }")
    "f" [intArg 2] == words [6]

end Production.Standard.General.Source.Raw.Tests
