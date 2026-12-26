import P3FinalCallbacks
import P3FinalSignatureCases
namespace Production.Standard.Final.Signatures.Controls
open General General.Spec General.Source Source.Sequence.Fold
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

def inlineKind (params : String) := do
  let h ← header params
  let [r] ← helpers h | none
  return (Defaults.signatureOK r.literal, r.holes.length,
    (Defaults.requirements r.literal).allowed)
#guard inlineKind "x:int,f:=proc(a:int)->int{return a}" == some (true,0,true)
#guard inlineKind "x:int,f:=proc(a:int)->int{return x}" == some (false,0,false)
#guard inlineKind "x:$T,f:proc(a:T)->T=proc(a:T)->T{return a}" == some (true,0,true)
#guard inlineKind "x:int,f:proc(a:int)->int=proc(a:$X)->X{return a}" == some (true,1,true)
#guard inlineKind "x:int,f:proc(a:int)->int" == none
#guard inlineKind "x:int,f:=proc(a:int)->int{x:=a;return x}" == some (true,0,true)
#guard ((header "n:int").map fun h => anyInt h none 0) == some false
#guard ((header "#any_int n:int").map fun h => anyInt h none 0) == some true

def which (label : Option String) (idx : Nat) := do
  let h ← header "a:int,#any_int b:int"
  return anyInt h label idx
#guard which (some "b") 0 == some true
#guard which (some "a") 1 == some false
#guard which none 0 == some false
#guard which none 1 == some true

end Production.Standard.Final.Signatures.Controls
