import P3GeneralSourceMixedGroupCases
import P3GeneralSourceDependentRequestCases

namespace Production.Standard.General.Source.Raw.Tests.PatternGroupCases
open PartC RequestTests Request ProbeRunCases
open GroupPortCases (expect)
open VariadicGroupCases (pair reversed rejected)
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 36000

-- An impossible projection can disqualify a member. Missing
-- representation and contextual information leave it pending.
def sliceChoice := pair "x:int" "x:[]$T"
#guard expect sliceChoice "n:=1;" "pick(n)"
#guard expect (reversed sliceChoice) "" "pick(x=1)"
#guard expect sliceChoice "a:[]bool;" "pick(a)" false
#guard rejected sliceChoice "" "pick(true)"
#guard expect (pair "x:int" "x:^$T") "" "pick(1)"
#guard expect (pair "x:int" "x:[2]$T") "" "pick(1)"
#guard expect (pair "x:int" "x:[2]$T") "a:[2]bool;" "pick(a)" false
-- A scalar can initialize a known array, but cannot provide its
-- generic element type by projection. Keep the conversion distinct.
#guard openCase (pair "x:bool" "x:[2]int") "n:=pick(1)"
#guard expect (pair "x:int" "x:[2]int") "" "pick(1)"
#guard expect (pair "x:int" "x:[dynamic]$T") "" "pick(1)"
def callable := "succ::proc(x:int)->int{return x+1}\n" ++ pair "x:int" "x:proc(v:$T)->T"
#guard expect callable "" "pick(1)"
#guard expect callable "" "pick(succ)" false
#guard expect (pair "x:int" "x:map[string]$T") "" "pick(1)"
#guard expect (pair "x:[]int" "x:[][]$T") "a:[]int;" "pick(a)"
def grid := pair "x:[]int" "x:[][]$T"
def selectsBool (ds c : String) :=
  DependentRequestCases.observed (DependentRequestCases.query ds c "vet") == some (.native "bool")
#guard selectsBool grid "pick([][]int{})"
#guard selectsBool ("rows::proc()->[][]int{return {}}\n" ++ grid) "pick(rows())"
#guard openCase grid "a:[][]int;n:=pick(a)"
#guard expect (pair "x:int,y:bool" "x:$T,y:T") "" "pick(1,true)"
#guard expect (pair "x:int,y:bool" "x:$T,y:T") "" "pick(y=true,x=1)"
#guard expect (MixedGroupCases.give ++ pair "x:int,y:bool" "x:$T,y:T") "" "pick(give())"
#guard expect (pair "x:int,y:bool" "x:$T,y:T") "" "pick(1,2)" false
#guard openCase ("Node::struct{n:int}\n" ++ pair "x:Node" "x:[]$T")
  "v:Node;n:=pick(v)"
#guard openCase ("Node::struct{n:int}\n" ++ pair "x:[]Node" "x:[][]$T")
  "v:[]Node;n:=pick(v)"
#guard openCase (MixedGroupCases.condition sliceChoice "missing(T)") "a:[]int;n:=pick(a)"
#guard !Types.lacksPath [.slice] (.declared (("/p/s.thor",1,2),[]))
#guard Types.lacksPath [.representation,.slice] (.native "int")
#guard !Types.lacksPath [.representation,.slice] (.declared (("/p/s.thor",1,2),[]))
#guard Types.lacksPath [.slice,.slice] (.slice (.native "int"))
#guard !Types.lacksPath [.slice,.slice] (.slice (.slice (.native "int")))

-- A type argument, a result query and an actual value each retain
-- their own origin. Erase precisely the type argument.
def explicit := pair "x:int" "$T:typeid,n:T"
def both := pair "x:int,y:int" "$T:typeid,n:T"
def simple := pair "x:int" "$T:typeid"
#guard expect simple "" "pick(42)"
#guard expect simple "" "pick(int)" false
#guard expect (reversed simple) "" "pick(bool)" false
#guard selectsBool (pair "v:typeid" "$T:typeid") "pick(int)"
#guard selectsBool (pair "v:typeid" "x:bool") "pick(true)"
-- A value of type typeid is distinct from a type argument. Carrying
-- the value through an executable header still needs a storage rule.
#guard openCase (pair "v:typeid" "$T:typeid") "n:=pick(int)"
#guard expect explicit "" "pick(1)"
#guard expect explicit "" "pick(int,42)" false
#guard expect explicit "" "pick(bool,true)" false
#guard expect explicit "" "pick(bool,n=true)" false
#guard rejected explicit "" "pick(n=true,T=bool)"
#guard rejected explicit "" "pick(T=bool,n=true)"
#guard rejected (reversed explicit) "N::int;" "pick(n=42,T=N)"
#guard rejected explicit "" "pick(n=1,T=ti.result_type_of(plus(1)))"
#guard expect explicit "" "pick(ti.result_type_of(plus(1)),n=1)" false
#guard expect explicit "N::int;" "pick(N,42)" false
#guard expect explicit "" "pick(ti.result_type_of(plus(1)),42)" false "vet"
#guard expect both "" "pick(1,2)"
#guard expect (reversed both) "" "pick(int,2)" false
#guard rejected both "" "pick(int,false)"
#guard rejected explicit "" "pick(bool,1)"
#guard rejected explicit "" "pick(int)"
#guard rejected explicit "" "pick(1,true)"
#guard expect (pair "x:int" "$T:typeid,n:T=0") "" "pick(int)" false
#guard expect (pair "x:int" "$T:typeid,r:..T") "" "pick(int,1,2)" false
#guard expect (pair "x:int" "$T:typeid,r:..T") "a:[]bool;" "pick(bool,..a)" false
#guard expect (pair "x:int" "$T:typeid,r:..T") "a:[]int;" "pick(int,r=a)" false

-- Execute, without a type query, across a hole in the written
-- arguments. A type-only nested call cannot alter the counter.
def run := "plain::proc(a:bool)->int{return 0}
digits::proc(a:int,$T:typeid,x:T,b:int=2)->int{return a*10+b}
pick::proc{plain,digits}
"
#guard succeeds run "if pick(4,bool,false)!=42 || pick(4,int,0,b=3)!=43{spin()}"
#guard succeeds run "if pick(false)!=0{spin()}"
def bump := run ++ "inc::proc(p:^int)->int{p^+=1;return p^}\n"
#guard succeeds (bump ++ slow)
  "n:=0;x:=pick(inc(&n),ti.result_type_of(bottom()),inc(&n),inc(&n));if n!=3||x!=13{spin()}"
#guard succeeds bump
  "n:=0;x:=pick(inc(&n),ti.result_type_of(inc(&n)),inc(&n),inc(&n));if n!=3||x!=13{spin()}"
#guard succeeds bump
  "n:=0;x:=pick(4,ti.result_type_of(inc(&n)),1);if x!=42||n!=0{spin()}" "vet"
#guard succeeds bump
  "n:>0;{n:=1;x:=pick(4,ti.result_type_of(inc(&n)),1);if x!=42||n!=1{spin()}}"
#guard (Jobs.error (input bump "n:>0;x:=pick(1,ti.result_type_of(inc(&n)),2,3)")).map Cause.rule ==
  some "binding-immutable"
#guard (Jobs.error (input bump "n:=0;{n:>1;x:=pick(4,ti.result_type_of(inc(&n)),1)}")).map Cause.rule ==
  some "binding-immutable"
#guard !succeeds bump "n::0;x:=pick(1,ti.result_type_of(inc(&n)),2,3)"
#guard !succeeds bump "x:=pick(1,ti.result_type_of(inc(&0)),2,3)"
#guard !succeeds bump "n:=false;x:=pick(1,ti.result_type_of(inc(&n)),2,3)"
#guard InstanceCases.compiled (input run "x:=pick(4,bool,false)") == some (1,[0],[[[0],[1]]])
#guard Jobs.out (input run "x:=#run pick(4,int,1);if x!=42{spin()}" "run") == Jobs.expected [42]

-- A constant provider has no runtime slot. An unresolved provider
-- must not be treated as an ordinary fallback.
def staged := "inc::fn(n:int)->int{n+1}
plain::proc(a:int)->int{return a}
ask::proc($f:fn(int)->int)->int{return #run f(41)}
pick::proc{plain,ask}
"
#guard succeeds staged "if pick(42)!=42{spin()}"
#guard Jobs.out (input staged "x:=pick(inc);if x!=42{spin()}") == Jobs.expected [42]
#guard Jobs.out (input staged "x:ti.result_type_of(pick(inc))=pick(inc);if x!=42{spin()}" "vet") ==
  Jobs.expected [42]
#guard !succeeds staged "v:fn(int)->int=inc;n:=pick(v)"
#guard !succeeds (staged.replace "fn(int)" "fn(Missing)") "x:=pick(42)"

end Production.Standard.General.Source.Raw.Tests.PatternGroupCases
