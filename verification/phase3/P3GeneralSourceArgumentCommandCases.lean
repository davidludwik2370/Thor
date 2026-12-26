import P3GeneralSourceProbeRunCases
import P3GeneralSourceArgumentFocus

namespace Production.Standard.General.Source.Raw.Tests.ArgumentCommandCases
open PartC RequestTests ProbeRunCases Compile
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000

def pair := "a::proc($N:int)->int{return 1}\nb::proc(x:int)->int{return 2}\npick::proc{a,b}\n"
def check (stmt : String) (expected : List Nat) (cmd := "build") (flags : List String := [])
    (extra := "") :=
  Jobs.out (input (pair ++ extra) stmt cmd flags) == Jobs.expected expected

-- The packet contains just source bytes and normal CLI options.
-- Check the result at runtime as well as the number and order of jobs.
#guard check "x:=pick(twice(21));if x!=2{spin()}" [] "run" ["-debug"]
#guard check "x:=pick(twice(21));if x!=2{spin()}" [] "vet" Jobs.required
#guard check "x:=pick(plus(41));if x!=1{spin()}" [42,1] "vet" Jobs.aggressive
#guard check "x:=pick(pick(#run pick(42)));if x!=2{spin()}" [1]
#guard check "if pick(#run plus(21))!=1{spin()}" [22]
#guard check "x:=pick(#runtime twice(7));if x!=2{spin()}" []
#guard check "x:=#runtime pick(twice(7));if x!=2{spin()}" []
#guard check "x:=#run pick(#run plus(6));if x!=1{spin()}" [7,1]
#guard check "a:=#run plus(2);b:=pick(twice(3));d:=#run plus(8);if a+b+d!=13{spin()}" [3,6,9]
#guard check "q:=#run plus(1)+pick(twice(2))+#run plus(5);if q!=9{spin()}" [2,4,6]
#guard check "x,y:=#run plus(1),pick(twice(3));if x+y!=3{spin()}" [2,6]
#guard check "x,y:=pick(twice(1)),pick(twice(3));if x+y!=2{spin()}" [2,6]
#guard check "x:=0;x=pick(twice(2));x+=pick(twice(3));if x!=2{spin()}" [4,6]
#guard check "pick(twice(1));defer pick(twice(3))" [2,6]
#guard check "n:=4;q:=pick(twice(n));if q!=2{spin()}" []
#guard check "n::4;q:=pick(twice(n));if q!=1{spin()}" [8]
#guard check "n:=4;q:=pick(twice(n));{n::4;if pick(twice(n))!=1{spin()}};if q!=2{spin()}" [8]
#guard check "x:=pick(twice(#run plus(20)));if x!=1{spin()}" [21,42]
#guard check "x:=pick(plus(#run twice(20)));if x!=2{spin()}" [40]
#guard check "x:=plus(y=pick(twice(3)),x=pick(twice(4)));if x!=2{spin()}" [6,8]
#guard check "x:=plus(y=#run plus(4),x=pick(twice(2)));if x!=6{spin()}" [5,4]
#guard check "x:=plus(pick(#run plus(20)),pick(#run plus(41)));if x!=2{spin()}" [21,42]
#guard check "x:=pick(twice(1));x=pick(twice(1))" [2,2]
#guard check "x:=pick(twice(1));if x!=1{spin()}" [13,2] "run" [] "K::#run plus(12)\n"

end Production.Standard.General.Source.Raw.Tests.ArgumentCommandCases
