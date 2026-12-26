import P3GeneralSourceArgumentCommandCases

namespace Production.Standard.General.Source.Raw.Tests.ArgumentCommandCases
open PartC RequestTests ProbeRunCases Compile
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000

def tags := "tag::proc($N:int)->int{return N}\n"
def wrap := tags ++ "wrap::proc($N:int)->int{return tag(#run plus(N))}\n"
def forwarded := "wrap::proc(x:int)->int{return pick(twice(x))}\n"
def containsJob := "twiceInput::proc(x:int)->int{v:=pick(twice(20));return v+x}\n"

#guard check "if wrap(1)!=2{spin()}" [2] "run" [] wrap
#guard check "if wrap(1)!=2||wrap(1)!=2{spin()}" [2] "vet" [] wrap
#guard check "if wrap(1)!=2||wrap(2)!=3{spin()}" [2,3] "build" [] wrap
#guard check "if wrap(2)!=3||wrap(1)!=2{spin()}" [3,2] "run" [] wrap
#guard check "if wrap(4)!=2{spin()}" [] "build" [] forwarded
#guard check "if twiceInput(41)!=42{spin()}" [40] "run" [] containsJob
#guard check "x:=#run twiceInput(41);if x!=42{spin()}" [40,42] "run" [] containsJob
#guard check "if tag(#run plus(6))!=7{spin()}" [7] "vet" [] tags
#guard check "if tag(#run plus(6))+tag(#run plus(6))!=14{spin()}" [7,7] "run" [] tags
#guard check "if tag(1+(#run plus(6)))!=8{spin()}" [7] "build" [] tags
#guard check "x:=tag(#run plus(2));if wrap(x)!=2{spin()}" [3] "vet" [] (tags ++ forwarded)
#guard check "x:=tag(#run plus(2));if wrap(2)!=3{spin()}" [3,3] "build" [] wrap
#guard check "x:=wrap(2);if tag(#run plus(2))!=3{spin()}" [3,3] "build" [] wrap
#guard check "x:=tag(#run plus(2));if x!=3{spin()}" [3] "build" [] wrap
-- A short-circuited operand behind a runtime test keeps its call.
#guard check "if wrap(1)!=2||pick(twice(2))!=2{spin()}" [2] "build" [] wrap
#guard check "if wrap(1)!=2{spin()};if pick(twice(2))!=1{spin()}" [2,4] "build" [] wrap

def conditional := "f::proc($N:int)->int where N>1{return N}\n"
#guard check "if f(#run plus(1))!=2{spin()}" [2] "build" [] conditional
#guard (Jobs.out (input conditional "q:=f(#run plus(0))")).isNone
#guard (Jobs.out (input tags "q:=tag(#runtime twice(1))")).isNone
#guard (Jobs.out (input tags "n:=7;q:=tag(twice(n))")).isNone
#guard (Jobs.out (input tags "q:=tag(#run plus(false))")).isNone
#guard (Jobs.out (input tags "q:=tag(#run plus(1));q:bool=true")).isNone
#guard (Jobs.error (input pair "n:=7;q:=pick(#run plus(n))")).map (·.rule) == some "phase-run"
#guard (Jobs.error (input pair "q:>pick(#run plus(1));q=2")).map (·.rule) == some "binding-immutable"

end Production.Standard.General.Source.Raw.Tests.ArgumentCommandCases
