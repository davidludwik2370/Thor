import P3GeneralSourceInlineDecision
import P3GeneralSourceQueryDecisionCases

namespace Production.Standard.General.Source.Raw.Tests.InlineCases
open PartC RequestTests ProbeRunCases
open InstanceCases (tally)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000
def defs := "pick::proc(x:$T,f:=proc(n:T)->T{return n+1})->T{return f(x)}\n"
#guard succeeds defs "x:=pick(1);if x!=2{spin()}"

end Production.Standard.General.Source.Raw.Tests.InlineCases
