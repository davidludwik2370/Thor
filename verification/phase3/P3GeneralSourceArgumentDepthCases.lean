import P3GeneralSourceArgumentDepth
import P3GeneralSourceArgumentInstanceCases

namespace Production.Standard.General.Source.Raw.Tests.ArgumentCommandCases
open PartC RequestTests Process Request
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 90000000

-- Two staged arguments, specialized at seven different values.
-- The source has fewer call nodes than the fourteen decisions. Exhaustion is an open result.
def repeated := files ("plus::proc(x:int)->int{return x+1}\n" ++ tags ++
  "f::proc($N:int)->int{return tag(#run plus(N))+tag(#run plus(N))}\n" ++
  "main::proc(){x:=f(1)+f(2)+f(3)+f(4)+f(5)+f(6)+f(7);if x!=70{for {}}}\n")

def seen (x : Input) (extra : Nat) := do
  let hit ← Compile.trial host x 4 800 extra
  let .executable r := hit.leaf | none
  let state ← Flow.enter r.project.machine (Flow.initial [] [])
  guard (Flow.finish 1100 state == success)
  return hit.calls.map Prod.snd

#guard (Compile.trial host repeated 4 800).isNone
#guard seen repeated 1 == Jobs.expected [2,2,3,3,4,4,5,5,6,6,7,7,8,8]
#guard seen (ProbeRunCases.input wrap "if wrap(2)!=3{spin()}") 5 == Jobs.expected [3]

end Production.Standard.General.Source.Raw.Tests.ArgumentCommandCases
