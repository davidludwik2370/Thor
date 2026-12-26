import P3GeneralSourceProbeRunCases

namespace Production.Standard.General.Source.Raw.Tests.GroupPortCases
open PartC RequestTests Request ProbeRunCases
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 36000

-- Keep declarations independent of the expected winner. Different
-- result types make the second selection observable even in a query.
def groupOf (a b : String) (l r := "") :=
  "left::proc(x:" ++ a ++ l ++ ")->int{return 42}\n" ++
  "right::proc(x:" ++ b ++ r ++ ")->bool{return true}\n" ++
  "pick::proc{left,right}\n"

def expect (declarations setup call : String) (first := true) (cmd := "run") :=
  succeeds declarations (setup ++ "r:ti.result_type_of(" ++ call ++ ")=" ++ call ++
    (if first then ";if r!=42{spin()}" else ";if !r{spin()}")) cmd

def arrays := groupOf "[2]int" "[3]int"
def slices := groupOf "[]int" "[]bool"
def records := "A::struct{i:int}\nB::struct{i:int}\n"
def nominal := records ++ groupOf "A" "B"
def mixed := groupOf "[]int" "[]int" ",n:int" ",n:bool"

#guard expect arrays "x:[2]int;" "pick(x)"
#guard expect (arrays.replace "left,right" "right,left") "x:[2]int;" "pick(x)" true "vet"
#guard expect arrays "x:[3]int;" "pick(x)" false
#guard expect (groupOf "[2]int" "[2]bool") "x:[2]int;" "pick(x)"
#guard expect (groupOf "[][2]int" "[][3]int") "x:[][2]int;" "pick(x)"
#guard expect slices "x:[]bool;" "pick(x)" false
#guard expect slices "xs:[2]int;" "pick(xs[:])"
#guard expect (groupOf "[dynamic]int" "[]int") "x:[dynamic]int;" "pick(x)"
#guard expect (groupOf "^int" "^bool") "x:^int;" "pick(x)"
#guard expect nominal "x:A;" "pick(x)"
#guard expect nominal "x:B;" "pick(x)" false "vet"
#guard expect (nominal ++ "V::A\nalias::pick") "a:V;" "alias(a)"
#guard expect (slices ++ "give::proc()->[]int{x:[]int;return x}") "" "pick(give())"
#guard succeeds (slices ++ "relay::proc(x:[]int)->int{return pick(x)}")
  "a:[]int;if relay(a)!=42{spin()}"

-- No storage or execution is required to select an output type.
def fromReturn (x y : String) :=
  ProbeCases.result (groupOf x y ++ "supply::proc()->" ++ x ++ "{spin()}") "pick(supply())"
#guard fromReturn "map[int]int" "map[int]bool" == ProbeCases.number
#guard fromReturn "^int" "rawptr" == ProbeCases.number
#guard fromReturn "[dynamic]int" "[]int" == ProbeCases.number
#guard fromReturn "[2]int" "[3]int" == ProbeCases.number
#guard ProbeCases.result (nominal ++ "supply::proc()->B{spin()}") "pick(supply())" ==
  some (.native "bool")

-- Route by name and width before comparing. Default penalties, scalar
-- representability and exact non-scalar ports all contribute.
#guard expect mixed "x:[]int;" "pick(n=1,x=x)"
#guard expect mixed "x:[]int;" "pick(x,true)" false
def pack := mixed ++ "both::proc()->([]int,int){x:[]int;return x,3}"
#guard expect pack "" "pick(both())"
#guard succeeds pack "if pick(both())!=42{spin()}" "run"
def defaults := groupOf "[]int" "[]int" "" ",n:int=0"
#guard expect defaults "x:[]int;" "pick(x)"
#guard expect defaults "x:[]int;" "pick(x,3)" false
def narrow := groupOf "[]int" "[]int" ",n:i8" ",n:u8"
#guard expect narrow "x:[]int;" "pick(x,128)" false
#guard succeeds narrow "x:[]int;if !pick(x,128){spin()}" "run"
#guard badAt narrow "x:[]int;r:ti.result_type_of(pick(x,1))" "ti.result_type_of(pick(x,1))" "call-query"
#guard badAt slices "x:[]i32;r:ti.result_type_of(pick(x))" "ti.result_type_of(pick(x))" "call-query"
#guard badAt slices "x:[]int;r:ti.result_type_of(pick(x,1))" "ti.result_type_of(pick(x,1))" "call-query" "vet"
#guard badAt (records ++ groupOf "A" "A" ",n:i8" ",n:u8")
  "a:A;r:ti.result_type_of(pick(a,2))" "ti.result_type_of(pick(a,2))" "call-query"

-- Nominal layout may entail a promotion. A strictly worse floor can
-- be discarded. Tying or beating the best checked rank stays open.
#guard expect (records ++ groupOf "A" "B" ",n:int" ",n:i32") "a:A;" "pick(a,1)"
#guard expect (records ++ groupOf "A" "B" ",n:i32" ",n:bool") "a:A;" "pick(a,1)"
#guard openCase (records ++ groupOf "A" "B" ",n:i32" ",n:int")
  "a:A;r:ti.result_type_of(pick(a,1))"
#guard openCase (records ++ groupOf "A" "B" ",n:int=1")
  "a:A;r:ti.result_type_of(pick(a))"
#guard openCase (records ++ groupOf "A" "B" ",n:int=1,k:int=2")
  "a:A;r:ti.result_type_of(pick(a))"
#guard openCase ("A::struct{i:int}\nU::union{A,int}\n" ++ groupOf "A" "U" ",n:int=0")
  "a:A;r:ti.result_type_of(pick(a))"
#guard expect (groupOf "int" "[3]int") "" "pick(2)"
#guard expect (groupOf "int" "[3]int") "x:[3]int;" "pick(x)" false
#guard openCase (groupOf "int" "[3]int") "r:ti.result_type_of(pick(true))"

-- Equal native encodings may hide different promises. They do not
-- justify giving a strict advantage to the syntactically equal type.
open Types.Family in
#guard typedFloor (.slice (.callable true "odin" [] []))
  (.slice (.callable false "odin" [] [])) == some 0
open Types.Family in
#guard typedFloor (.set (.native "int")) (.map (.native "int") (.aggregate "struct" [])) == some 0
#guard fromReturn "set[int]" "set[bool]" == ProbeCases.number

-- Being constructible after selection is not a rank. A pretyped
-- operand, by contrast, contributes an exact conversion.
def big := groupOf "Integer" "bool"
#guard openCase big "if pick(1)!=42{spin()}"
#guard openCase big "r:ti.result_type_of(pick(1))"
#guard succeeds big "x~:=Integer(1);if pick(x)!=42{spin()}" "run"


-- Receiver overloading is independent of overloads in the argument.
-- Resolve an already typed procedure without consulting its result
-- value. Distinct formal names are immaterial to native identity.
def callbacks := "func::proc(x:int)->int{return x+1}
truth::proc(x:bool)->bool{return !x}
left::proc(x:proc(k:int)->int)->int{return x(41)}
right::proc(x:proc(k:bool)->bool)->bool{return x(true)}
pick::proc{left,right}
"
#guard succeeds callbacks "if pick(func)!=42{spin()}" "run"
#guard expect callbacks "" "pick(func)"
#guard expect callbacks "" "pick(x=(func))" true "vet"
#guard expect (callbacks ++ "inc::func") "" "pick(inc)"
#guard expect callbacks "c:proc(x:int)->int=func;" "pick(c)"
#guard expect (callbacks ++ "supply::proc()->proc(x:int)->int{return func}") "" "pick(supply())"
#guard succeeds callbacks "r:ti.result_type_of(pick(truth))=pick(truth);if r{spin()}" "run"
#guard openCase (callbacks ++ "choices::proc{func,truth}") "r:ti.result_type_of(pick(choices))"
#guard badAt (callbacks ++ "bad::proc(x:int)->int{return false}") "R::ti.result_type_of(pick(bad))" "false"
def procedureArg := "func::proc(x:int)->int{return x}\n"
#guard expect (procedureArg ++ groupOf "proc(x:int)->int" "proc(x:int)->bool") "" "pick(func)"
#guard expect (procedureArg ++ groupOf "proc(x:int)->int" "proc(x:bool)->int") "" "pick(func)"


end Production.Standard.General.Source.Raw.Tests.GroupPortCases
