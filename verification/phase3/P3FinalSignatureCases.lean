import P3FinalSignatures
import P3FinalSyntaxCases
namespace Production.Standard.Final.Signatures.Controls
open General General.Spec General.Source Scopes.Controls Written.Controls
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

def header (params : String) := (member ("f::proc(" ++ params ++ "){}")).bind read
def shape (params : String) := (header params).map fun h =>
  (h.ins.map SlotText.name,order h,(patterns h).map (·.uses.length),
    (dimensions h).map (·.occurrences.length))
#guard shape "x,y:int" == some (["x","y"],[],[],[])
#guard shape "a,b:[]$T" == some (["a","b"],["$T"],[2],[])
#guard shape "x:[$N]$T,y:[$N]$T" == some (["x","y"],["N","$T"],[2],[2])
#guard shape "$T:typeid=int,n:T=2" == some (["T","n"],["$T"],[],[])
#guard shape "x:$T,$y:int,z:[]$U" == some (["x","y","z"],["$T","y","$U"],[1,1],[])
#guard shape "op:proc(a,b:$T)->$U" == some (["op"],["$T","$U"],[2,1],[])
#guard (header "xs:..$T").map (·.ins.map SlotText.rest) == some [true]
#guard (header "a:[]int,b:int").map (·.ins.map SlotText.rest) == some [false,false]
def caller (params : String) := (header params).bind fun h => do
  metadata h.ins.dropLast (← h.ins.getLast?)
#guard caller "x:int,y:int,s:=#caller_expression(y)" == some (false,.argument 1)
#guard caller "x:int,y:int,s:> #caller_expression(x)" == some (true,.argument 0)
#guard caller "x:int,s:=#caller_location" == some (false,.location)
#guard caller "x:int,s:=#caller_expression(z)" == none
#guard caller "x:int,s:=#caller_expression(s)" == none
def initKind (code : String) := do
  let v ← first ("main::proc(){" ++ code ++ "}")
  return Written.kind (← Written.initializer v.node)
#guard initKind "if x:=2; x>1 {}" == some "Declaration"
#guard initKind "if x>1 {}" == none
#guard initKind "for i:=0;i<2;i+=1 {}" == some "Declaration"
def label (j : Nat) := do
  let v ← first "main::proc(){switch n {case 1: f(); case: g()}}"
  let body ← Raw.child v.node "body"
  let arm ← (v.down body []).step (fun _ => none) 0
  Raw.spelling v.unit (← arm.step (fun _ => none) j).node
#guard label 0 == some "1"
#guard label 1 == some "f()"
#guard label 2 == none
end Production.Standard.Final.Signatures.Controls
