import P3GeneralSourceProbeRunCases

namespace Production.Standard.General.Source.Raw.Tests.GroupCases
open PartC RequestTests Request ProbeRunCases
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000

def groupHead := "integer::proc(x:int)->int{return x+1}
boolean::proc(x:bool)->bool{return !x}
pick::proc{integer,boolean}
"

-- An invocation, a type query and a hoisted alias use the same group.
#guard succeeds groupHead "x:=pick(1);if x!=2{spin()}"
#guard succeeds groupHead "if pick(true){spin()}"
#guard succeeds groupHead "r:=pick(x=2);if r!=3{spin()}"
#guard succeeds (groupHead ++ "R::ti.result_type_of(pick(2))") "v:R=pick(2);if v!=3{spin()}"
#guard succeeds (groupHead ++ "R::ti.result_type_of((pick(x=false)))") "v:R=pick(false);if !v{spin()}" "vet"
#guard succeeds ("i::integer\n" ++ groupHead.replace "integer,boolean" "i,boolean") "if pick(3)!=4{spin()}"
#guard succeeds (groupHead ++ "alias::pick\nR::ti.result_type_of(alias(1))") "r:R=alias(2);if r!=3{spin()}"
#guard succeeds groupHead "alias::pick; r:ti.result_type_of(alias(2))=alias(1);if r!=2{spin()}"
#guard succeeds (groupHead ++ "R::ti.result_type_of(pick(plus(1)))") "x:R=pick(plus(1));if x!=3{spin()}"
#guard (api (input (groupHead ++ "a::integer") "")).any fun a =>
  a.signatures.contains ("pick","proc group",["integer","boolean"],[]) &&
  a.signatures.contains ("a","proc alias",["integer"],[])

-- Viability is decided before ranking. Source order cannot break ties.
def numbers := "intProc::proc(x:int)->int{return 1}
realProc::proc(x:f64)->bool{return true}
otherProc::proc(x:i32)->string{return \"i32\"}
pick::proc{otherProc,realProc,intProc}
"
#guard ProbeCases.result numbers "pick(2)" == some (.native "int")
#guard ProbeCases.result numbers "pick(2.0)" == some (.native "bool")
#guard succeeds numbers "if pick(1)!=1{spin()}"
#guard succeeds numbers "r:i32=2;if pick(r)!=\"i32\"{spin()}"
#guard succeeds numbers "r:f64=2;if !pick(r){spin()}"
#guard succeeds numbers "r:i32=2;v:ti.result_type_of(pick(r))=pick(r);if v!=\"i32\"{spin()}"
#guard succeeds (numbers.replace "otherProc,realProc,intProc" "intProc,realProc,otherProc")
  "r:ti.result_type_of(pick(2.0))=pick(3.0);if !r{spin()}" "run"
def tie := numbers.replace "otherProc,realProc,intProc" "otherProc,intProc"
#guard badAt tie "x:ti.result_type_of(pick(1.0))" "ti.result_type_of(pick(1.0))" "call-query"
#guard badAt tie "x:ti.result_type_of(pick(false))" "ti.result_type_of(pick(false))" "call-query" "run"
#guard badAt groupHead "x:ti.result_type_of(pick(1.5))" "ti.result_type_of(pick(1.5))" "call-query"
#guard badAt groupHead "r:ti.result_type_of(pick(b=true))" "ti.result_type_of(pick(b=true))" "call-query"
#guard badAt groupHead "r:ti.result_type_of(pick())" "ti.result_type_of(pick())" "call-query"
def narrow := "wide::proc(x:i32)->int{return 1}
small::proc(x:i8)->bool{return true}
pick::proc{small,wide}
"
#guard ProbeCases.result narrow "pick(128)" == some (.native "int")
#guard badAt narrow "r:ti.result_type_of(pick(127))" "ti.result_type_of(pick(127))" "call-query"

def optional := groupHead.replace "int)->int{return x+1}" "int,b:=2)->int{return x+b}"
#guard succeeds optional "if pick(1)!=3{spin()}"
#guard succeeds optional "if pick(1,7)!=8{spin()}"
#guard succeeds optional "r:ti.result_type_of(pick(b=1,x=2))=pick(b=3,x=2);if r!=5{spin()}"
def longer := optional.replace "x:bool)->bool{return !x}" "x:int)->bool{return true}"
#guard succeeds longer "x:ti.result_type_of(pick(3))=pick(1);if !x{spin()}"
#guard succeeds longer "x:ti.result_type_of(pick(3,4))=pick(1,2);if x!=3{spin()}"
def two := groupHead.replace "x:int)->int{return x+1}" "x,y:int)->int{return x+y}"
#guard succeeds (two ++ "pair::proc()->(int,int){return 20,22}") "x:ti.result_type_of(pick(pair()))=pick(pair());if x!=42{spin()}"

-- The selected output list retains its own names. Neither the
-- selected procedure nor the expression supplying its input can run.
def grouped := slow ++ ProbeCases.pair ++
  "other::proc(x:bool)->int{return 2}\npick::proc{pair,other}\nR::ti.result_type_of(pick(bottom()))"
#guard (api (input grouped "")).map (·.reflection) == some [("R","struct{total:int,valid:bool}")]
#guard succeeds grouped "" "run"
#guard succeeds (groupHead.replace "return x+1" "spin();return x+1") "r:ti.result_type_of(pick(1))=3"
#guard badAt (groupHead.replace "return !x" "return 3") "v:=pick(1)" "3"
#guard openCase (groupHead.replace "integer,boolean" "integer,boolean,integer") ""
#guard openCase (groupHead.replace "x:bool)->bool{return !x}" "x:int)->bool{return true}") ""
#guard succeeds (groupHead.replace "x:bool)->bool{return !x}" "x:..int)->bool{return true}")
  "r:ti.result_type_of(pick(1))=pick(1);if r!=2{spin()}"
#guard succeeds (groupHead.replace "x:bool" "x:$T")
  "r:ti.result_type_of(pick(1))=pick(1);if r!=2{spin()}"
#guard openCase groupHead "r:ti.result_type_of(pick(missing()))=4"
#guard badAt groupHead "r:ti.result_type_of(pick(plus(true)))" "true"
#guard badAt groupHead "r:ti.result_type_of(pick(plus(x=(false))))" "(false)" "program-odin" "vet"
#guard badAt "" "r:ti.result_type_of(plus(spin()))" "spin()"
#guard badAt "" "r:ti.result_type_of(plus(y=1,x=false))" "false"
#guard badAt "" "r:ti.result_type_of(plus(wrong=2))" "ti.result_type_of(plus(wrong=2))" "call-query"
#guard badAt "" "r:ti.result_type_of(plus(1) when true else plus(2))"
  "ti.result_type_of(plus(1) when true else plus(2))" "call-query"
#guard succeeds "" "r:ti.result_type_of(((plus(1))))=3"
#guard badAt "R::ti.result_type_of(..plus(1))" "" "ti.result_type_of(..plus(1))" "call-query"
#guard badAt "R::ti.result_type_of(..spin())" "" "ti.result_type_of(..spin())" "call-query"
#guard succeeds "" "when false {r:ti.result_type_of(plus(true))=3}"
#guard succeeds "" "R::ti.result_type_of(plus(2)) when true else ti.result_type_of(plus(true));x:R=2"

-- When two results have compatible function types, only the selected
-- declaration supplies names for the next (also unevaluated) call.
def returnsCallback := "left::proc(x:int)->proc(n:int)->(x1,y1:int){return nil}
right::proc(x:bool)->proc(k:int)->(x2,y2:int){return nil}
pick::proc{left,right}
"
def labels (a b : String) :=
  some (Ground.aggregate "struct" [(a,.native "int"),(b,.native "int")])
#guard ProbeCases.result returnsCallback "pick(true)(k=2)" == labels "x2" "y2"
#guard ProbeCases.result returnsCallback "pick(7)(n=2)" == labels "x1" "y1"
#guard ProbeCases.result returnsCallback "pick(true)(n=2)" == none
#guard ProbeCases.result returnsCallback "pick(7)(k=2)" == none
#guard ProbeCases.result returnsCallback "pick(7)(n=false)" == none

-- A group can return a value on one call and no value on another.
def sometimes := groupHead.replace "->bool{return !x}" "{spin()}"
#guard succeeds sometimes "x:ti.result_type_of(pick(1))=1"
#guard badAt sometimes "x:ti.result_type_of(pick(false))" "ti.result_type_of(pick(false))" "call-query"
#guard badAt groupHead "x:ti.result_type_of(pick(plus(y=true,x=1)))" "true"
#guard badAt "" "x:ti.result_type_of(plus(5,1,2))" "ti.result_type_of(plus(5,1,2))" "call-query"
#guard badAt "" "x:ti.result_type_of(plus(y=3))" "ti.result_type_of(plus(y=3))" "call-query"
#guard badAt "" "x:ti.result_type_of(plus(x=3,x=2))" "ti.result_type_of(plus(x=3,x=2))" "call-query"
#guard badAt "" "R::ti.result_type_of(plus(2)) when false else ti.result_type_of(plus(true))" "true"
#guard badAt "f::proc()->ti.result_type_of(plus(true)){return 3}" "" "true"
-- A preceding scalar parameter shadows the global plus. The query is
-- invalid regardless of the argument type that the global would accept.
#guard badAt "f::proc(plus:int,n:ti.result_type_of(plus(false)))->int{return 3}" ""
  "ti.result_type_of(plus(false))" "call-query"
#guard badAt "f::proc(plus:int,n:ti.result_type_of(plus(1)))->int{return 3}" ""
  "ti.result_type_of(plus(1))" "call-query"

end Production.Standard.General.Source.Raw.Tests.GroupCases
