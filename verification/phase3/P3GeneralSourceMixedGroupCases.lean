import P3GeneralSourceVariadicGroupCases
import P3GeneralSourceInstanceCases

namespace Production.Standard.General.Source.Raw.Tests.MixedGroupCases
open PartC RequestTests Request ProbeRunCases
open GroupPortCases (expect)
open VariadicGroupCases (reversed pair rejected)
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 36000

def fallback := pair "x:int" "x:$T"
def one := pair "x:int,a:=1" "x:$T"
def two := pair "x:int,a:=1,b:=2" "x:$T"
def three := pair "x:int,a:=1,b:=2,c:=3" "x:$T"
def condition (s : String) (test : String) :=
  s.replace "->bool{" ("->bool where " ++ test ++ " {")

#guard expect fallback "" "pick(1)"
#guard expect (reversed fallback) "" "pick(true)" false
#guard expect one "" "pick(1)"
#guard rejected two "" "pick(1)"
#guard expect three "" "pick(1)" false
#guard expect (pair "x:i8" "x:$T") "" "pick(1)" false
#guard expect (pair "x:i8" "x:$T") "" "pick(i8(1))"
#guard expect (condition fallback "T==bool") "" "pick(1)"
#guard expect (condition fallback "T==int") "" "pick(1)"
#guard expect (condition fallback "T==bool") "" "pick(true)" false
#guard rejected (condition fallback "T==int") "" "pick(true)"
#guard rejected fallback "" "pick(1,2)"
#guard expect (pair "x:int,y:int" "x:$T") "" "pick(1,2)"
#guard expect (pair "x:int" "x:$T,y:$U") "" "pick(1)"
#guard expect (pair "x:int" "x:$T,y:$U") "" "pick(true,1)" false

-- The winner must be independent of declaration order and a false
-- guard can remove a cheaper specialization.
#guard rejected (reversed two) "" "pick(1)" "vet"
#guard expect (reversed three) "" "pick(1)" false "build"
#guard expect (condition three "T==bool") "" "pick(1)"
#guard expect (condition three "T==int") "" "pick(1)" false
#guard expect (condition two "T==bool") "" "pick(1)"
#guard rejected (condition two "T==int") "" "pick(1)"
#guard expect (condition two "T==bool") "" "pick(true)" false "vet"
#guard expect (reversed (condition three "T==bool")) "" "pick(1)"
#guard expect fallback "" "pick(x=true)" false
#guard expect fallback "" "pick(x=42)"
#guard expect fallback "n:bool;" "pick(n)" false
#guard expect fallback "n:i8;" "pick(n)" false
#guard expect (fallback ++ "select::pick\n") "" "select(false)" false
#guard expect (pair "x:int" "y:$T") "" "pick(y=1)" false
#guard expect (pair "y:int" "x:$T") "" "pick(y=1)"
#guard expect (pair "y:int" "x:$T") "" "pick(x=1)" false
#guard rejected fallback "" "pick(z=1)"
#guard rejected fallback "" "pick()"
#guard rejected fallback "" "pick(x=1,x=2)"
#guard rejected (pair "x:$T" "x:$U") "" "pick(1)"

-- Placement can produce a type-dependent arity, a pack of supplied
-- results, or a rest. An empty rest cannot bind an element type.
def give := "give::proc()->(int,bool){return 2,true}\n"
#guard expect (give ++ pair "x:int" "x:$T,y:$U") "" "pick(give())" false
#guard expect (pair "x:int" "x:$T,y:$U") "" "pick(y=true,x=1)" false
#guard expect (pair "x:int" "r:..$T") "" "pick(true,false)" false
#guard expect (pair "x:int" "r:..$T") "" "pick(1)"
#guard expect (pair "x:int" "r:..$T") "v:[]bool;" "pick(..v)" false
#guard expect (pair "x:int" "r:..$T") "v:[]bool;" "pick(r=v)" false
#guard openCase (pair "x:int" "r:..$T") "v:=pick()"
#guard expect (pair "x:int" "r:[]$T") "v:[]bool;" "pick(v)" false
#guard expect (pair "x:int" "r:[]$T") "v:[]int;" "pick(v)" false
#guard expect (pair "x:int" "x:$T,k:=42") "" "pick(true)" false
#guard expect (pair "x:int" "x:$T,k:=42") "" "pick(true,1)" false
#guard expect (pair "x:int" "x:$T,k:=42") "" "pick(x=true,k=1)" false

-- An unsupported derivation cannot be treated as a failed condition.
#guard openCase (condition fallback "missing(T)") "v:=pick(1)"
#guard rejected (pair "x:int" "x:$T,y:T") "" "pick(true,1)"
#guard expect (pair "x:int" "x:[]$T") "" "pick(1)"
#guard openCase (pair "x:int" "x:$T") "v:=pick(missing())"
#guard openCase (fallback.replace "left,right" "right,right") "v:=pick(false)"

-- A type-only use still needs the instance but may never execute it.
def act := "single::proc(x:int)->int{return x+1}
echo::proc(x:$T)->T{return x}
pick::proc{single,echo}
"
#guard succeeds act "if pick(41)!=42||!pick(true)||pick(1)!=2{spin()}"
#guard succeeds act "if !pick(pick(false)==false){spin()}" "vet"
#guard succeeds (act ++ "R::ti.result_type_of(pick(true))") "v:R=true;if !v{spin()}"
#guard succeeds (act ++ "inc::proc(p:^int)->bool{p^+=1;return true}")
  "n:=0;x:ti.result_type_of(pick(inc(&n)))=pick(inc(&n));if n!=1||!x{spin()}"
#guard InstanceCases.tally act "x:=pick(42)" == some 0
#guard InstanceCases.tally act "x:=pick(true);y:=pick(false)" == some 1
#guard InstanceCases.tally act "x:=pick(true);y:=pick(i8(1))" == some 2
#guard InstanceCases.compiled (input act "x:ti.result_type_of(pick(true))=false") == some (1,[0],[])
#guard Jobs.out (input act "x:=#run pick(41);if x!=42{spin()}" "vet") == Jobs.expected [42]
#guard Jobs.out (input (pair "x:bool" "x:$T" |>.replace "->bool{return true}" "->int{return 42}")
  "x:=#run pick(41);if x!=42{spin()}" "run") == Jobs.expected [42]


-- A losing template needs a real symbolic signature. Checking it
-- does not trigger body evaluation or clear unrelated promises.
def dormant := "hold::proc(v:$A)->A{return v}\n"
def sleep (sig : String) := succeeds sig "" "vet"
#guard sleep dormant
#guard sleep ("@private " ++ dormant)
#guard sleep "hold::proc(v:[]$A)->A{return v[0]}"
#guard sleep "hold::proc(v:$A)->A{return missing(v)}"
#guard sleep "hold::proc(v:$A)->A where A==int{return v}"
#guard sleep (dormant ++ fallback)
#guard !sleep "hold::proc(v:$A)->Undefined{return v}"
#guard !sleep "hold::proc(v:$A,w:Undefined)->A{return v}"
#guard !sleep "hold::proc(v:$A)->A where A==bool{return v}\nother::proc(v:$A)->Unknown{return v}"
#guard !sleep "hold::proc(v:$A)->A{return v}\nother::proc(v:int)->int{return missing(v)}"
#guard !sleep "hold::proc(v:$A)->A{return v}\nother::proc(v:$A,v:int)->int{return v}"
#guard !sleep "hold::fn(v:$A)->A{return v}"
#guard !sleep "@(contract={.read(v)}) hold::proc(v:[]$A)->int{return len(v)}"
#guard sleep "hold::proc($A:typeid,v:A)->A{return v}"
#guard !sleep "hold::proc($A:typeid,v:A)->Missing{return v}"
#guard !succeeds "hold::proc(v:$A)->A{return missing(v)}" "x:=hold(1)"
#guard !succeeds "hold::proc(v:$A)->A{return missing(v)}" "x:ti.result_type_of(hold(1))"


end Production.Standard.General.Source.Raw.Tests.MixedGroupCases
