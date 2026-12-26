import P3GeneralSourceIndexedQueryCases

namespace Production.Standard.General.Source.Raw.Tests.ExpansionQueryCases
open PartC RequestTests ProbeRunCases
open ExaminedCases (ask)
open DependentRequestCases (mainCalls query observed)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 40000000

def localType (call : String) := "x:" ++ ask call ++ "=42;if x!=42{spin()}"

def shapes := slow ++ "S::struct{x,y:int}
add::proc(a,b:int)->int{return a+b}
zip::proc(x:int)->(a:int,b:int){return x,x}
dead::proc()->[2]int{spin();return [2]int{1,2}}
"

def accepts (call : String) (cmd := "build") := succeeds shapes (localType call) cmd
def refused (call : String) := badAt shapes (localType call) (ask call) "call-query"

#guard accepts "add(**[2]int{})"
#guard accepts "add(**[2]int{1,2})"
#guard accepts "add(**[1]int{},2)"
#guard accepts "add(2,**[1]int{})"
#guard accepts "add(**[1]int{},**[1]int{})"
#guard accepts "add(**S{})"
#guard accepts "add(**S{x=1})"
#guard accepts "add(**S{y=2,x=1})"
#guard accepts "(proc(x,y:int)->int{return x+y})(**S{})"
#guard accepts "add(**ti.result_type_of(zip(1)){})"
#guard accepts "add(**dead())" "run"
#guard accepts "add(**dead())" "build"
#guard accepts "add(**dead())" "vet"
#guard succeeds shapes ("a:=[2]int{1,2};" ++ localType "add(**a)")
#guard succeeds shapes ("s:=S{};" ++ localType "add(**s)")
#guard mainCalls (input shapes ("r:" ++ ask "add(**dead())" ++ "=42")) == some 0
#guard accepts "add(zip(1))" "run"
#guard accepts "add(zip(1))" "build"
#guard accepts "add(zip(1))" "vet"
#guard succeeds shapes "v:=add(zip(1));if v!=2{spin()}"
#guard refused "add(**[1]int{})"
#guard refused "add(**[3]int{})"
#guard badAt shapes (localType "add(**[2]bool{})") "**[2]bool{}"
#guard !accepts "add(**S{},4)"
#guard !accepts "add(**S{},a=4)"
#guard !accepts "**[2]int{}"
#guard !accepts "**S{}"
#guard !accepts "add(**[2]int{false,3})"
#guard !accepts "add(**[2]int{1,2,3})"
#guard !accepts "add(**[2]int{},false)"

-- An operand expanding to zero slots does not disappear from the
-- source tree. It requires a type just like every other argument.
def sizes := shapes ++ "z::proc()->int{return 1}
empty::proc()->[0]int{spin();return [0]int{}}
id::proc(x:$T)->T{return x}
"
def emptyOK (expr : String) (cmd := "build") := succeeds sizes (localType expr) cmd
#guard emptyOK "z(**[0]int{})"
#guard emptyOK "z((**[0]int{}))"
#guard emptyOK "z(**[0]int{},**[0]bool{})"
#guard emptyOK "add(**[0]int{},1,2)"
#guard emptyOK "add(1,**[0]int{},2)"
#guard emptyOK "add(1,2,**[0]int{})"
#guard emptyOK "add(1,**[0]int{},b=2)"
#guard emptyOK "plus(**[0]int{},2)"
#guard emptyOK "z(**empty())"
#guard emptyOK "z(**empty())" "run"
#guard emptyOK "z(**empty())" "vet"
#guard emptyOK "id(**[0]int{},2)"
#guard emptyOK "id(2,**[0]int{})"
#guard !emptyOK "z(x=**[0]int{})"
#guard !emptyOK "z(..[0]int{})"
#guard !emptyOK "add(b=1,**[0]int{},a=2)"
#guard !emptyOK "add(1,**[0]int{})"
#guard !emptyOK "z(**[1]int{})"
#guard badAt sizes ("r:" ++ ask "z(spin())" ++ "=42") "spin()"
#guard badAt sizes ("r:" ++ ask "add(1,spin(),2)" ++ "=42") "spin()"
#guard openCase sizes (localType "z(missing())")
#guard openCase sizes (localType "add(**missing)")
#guard openCase sizes (localType "missing(1)")
#guard refused "add(**1)"
#guard refused "add(**false)"
#guard refused "[1]int{2}(1)"
-- A nominal key alone does not expose its representation here.
#guard openCase shapes (localType "S{}(1)")
#guard refused "add(**[dynamic]int{})"
#guard refused "add(**[]int{1,2})"
#guard refused "add(**[0]int{})"
#guard refused "add(**zip(1))"

end Production.Standard.General.Source.Raw.Tests.ExpansionQueryCases
