import P3GeneralSourcePatternGroupCases

namespace Production.Standard.General.Source.Raw.Tests.SpecializedGroupCases
open PartC RequestTests Request ProbeRunCases
open GroupPortCases (expect)
open VariadicGroupCases (pair reversed rejected)
open DependentRequestCases (query)
open DependentCases (localBinders)
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 36000

def answers (ds call : String) (flag := true) :=
  DependentRequestCases.observed (query ds call) ==
    some (.native (if flag then "bool" else "int"))

def generic (pattern : String) := pair "x:$T" ("x:" ++ pattern)
def producer (ty : String) := "source::proc()->" ++ ty ++ "{return {}}\n"
def through (ty pat : String) (decls := "") (flag := true) :=
  answers (decls ++ "\n" ++ producer ty ++ generic pat) "pick(source())" flag
def slice := generic "$S/[]$E"
def named := "Numbers::distinct []int\n"

-- Direct calls and type-only probes must agree on the instantiated
-- header. Changing declaration order cannot change the winner.
#guard expect slice "a:[]int;" "pick(a)" false
#guard expect (reversed slice) "a:[]int;" "pick(a)" false "vet"
#guard expect slice "" "pick(1)"
#guard expect (reversed slice) "" "pick(true)" true "build"
#guard expect (pair "x:[]int" "x:$S/[]$E") "a:[]int;" "pick(a)"
#guard expect (pair "x:[]$T" "x:$S/[]$E") "a:[]int;" "pick(a)" false
#guard succeeds (pair "x:[]$T" "x:$S/[]$E") "a:[]int;if !pick(a){spin()}"
#guard expect ("Numbers::[]int\n" ++ slice) "a:Numbers;" "pick(x=a)" false
#guard expect ("Node::struct{x:int}\n" ++ slice) "a:Node;" "pick(a)"
#guard expect (generic "$S/int") "" "pick(1)" false
#guard expect (generic "$S/int") "" "pick(true)"
#guard expect (generic "$S/int") "a:f64;" "pick(a)"
#guard expect (generic "$S/^$V") "n:=0;" "pick(&n)" false
#guard expect (generic "$S/[dynamic]$E") "a:[dynamic]int;" "pick(a)" false
#guard expect (generic "$S/[dynamic]$E") "a:[]int;" "pick(a)"
#guard expect (generic "$S/$U") "" "pick(1)" false
#guard expect (generic "$S/^int") "n:=0;" "pick(&n)" false
#guard expect (generic "$S/proc(x:$V)->$R") "" "pick(1)"
#guard expect (generic "$S/map[$K]$V") "" "pick(1)"
#guard expect (pair "a:$T,b:bool" "a:$S/[]$E,b:E") "a:[]int;" "pick(b=1,a=a)" false
#guard expect (pair "a:$T,b:bool" "a:$S/[]$E,b:E") "a:[]int;" "pick(b=true,a=a)"
#guard expect (generic "$S/[]$E") "a:[]int;" "pick((a))" false
#guard succeeds (generic "$S/int") "if !pick(1)||pick(true)!=42{spin()}"

-- Projection alone does not check the constraint. Wrong lengths
-- and constant components must still rule out the candidate.
def two := generic "$S/[2]$E"
#guard expect two "a:[2]int;" "pick(a)" false
#guard expect two "a:[3]int;" "pick(a)"
#guard expect two "a:[]int;" "pick(a)"
#guard expect (generic "$S/[]int") "a:[]bool;" "pick(a)"
#guard expect (generic "$S/[]int") "a:[]int;" "pick(a)" false
#guard expect (generic "$S/[]$E/int") "a:[]int;" "pick(a)" false
#guard expect (generic "$S/[]$E/int") "a:[]bool;" "pick(a)"
#guard rejected (pair "x:bool" "x:$S/[2]$E") "a:[3]int;" "pick(a)"
#guard rejected (pair "x:bool" "x:$S/[]int") "a:[]bool;" "pick(a)" "vet"
#guard rejected (pair "x:bool" "x:$S/[]$E") "" "pick(42)"
#guard rejected (generic "[]$S/int") "a:[]int;" "pick(a)"
#guard expect (generic "[]$S/int") "a:[]bool;" "pick(a)"
#guard openCase (generic "$S/NoSuchType") "a:[]int;v:=pick(a)"

def constrained (test : String) (ds := slice) :=
  ds.replace "{return true}" (" where " ++ test ++ " {return true}")

#guard expect (constrained "E==int") "a:[]int;" "pick(a)" false
#guard expect (constrained "E==int") "a:[]bool;" "pick(a)"
#guard expect (constrained "E==bool") "a:[]int;" "pick(a)"
#guard expect (constrained "E==bool") "a:[]bool;" "pick(a)" false
#guard openCase (constrained "missing(E)") "a:[]int;v:=pick(a)"
#guard openCase (generic "$S/^int") "a:[^]int;v:=pick(a)"

-- The base type supplies the component. The outer witness still
-- refers to the argument's declared type, including across aliases.
#guard through "Numbers" "$S/[]$E" named
#guard through "Numbers" "$S/[]int" named
#guard through "Numbers" "$S/[]bool" named false
#guard through "[]Id" "$S/[]int" "Id::distinct int" false
#guard through "[][]int" "$S/[][]$E"
#guard through "[][]int" "$S/[][]bool" "" false
#guard through "map[string]int" "$S/map[$K]$V"
#guard through "map[string]int" "$S/map[int]$V" "" false
#guard through "map[string]int" "$S/map[$K]bool" "" false
#guard through "[]int" "$S/Numbers" named
#guard through "[]bool" "$S/Numbers" named false
#guard through "[]int" "$S/[]$E" "E::bool"
def rows := named ++ "Rows::distinct Numbers\n" ++ producer "Rows"
#guard answers (rows ++ constrained "S==Rows && E==int") "pick(source())"
#guard answers (rows ++ constrained "S==Numbers") "pick(source())" false
#guard answers (rows ++ constrained "S==[]int") "pick(source())" false
#guard answers (rows ++ constrained "E==Rows") "pick(source())" false
def dict := producer "map[string]int" ++ generic "$S/map[$K]$V"
#guard answers (constrained "K==string && V==int" dict) "pick(source())"
#guard answers (constrained "K==int && V==string" dict) "pick(source())" false

-- Distinct names stay significant to untyped constants. Once the
-- argument has a type the comparison sees through both outer names.
def scalarName := "Id::distinct int\n" ++ generic "$S/Id"
#guard answers scalarName "pick(1)" false
#guard answers scalarName "pick(1+2)" false
#guard answers scalarName "pick(int(1))"
#guard answers ("Id::int\n" ++ generic "$S/Id") "pick(1)"
#guard answers ("Id::distinct bool\n" ++ generic "$S/Id") "pick(true)" false
#guard answers ("Id::distinct bool\n" ++ generic "$S/Id") "pick(bool(true))"
def stringName := "Text::distinct string\n" ++ generic "$S/Text"
#guard answers stringName "pick(\"a\")" false
#guard answers stringName "pick(string(\"a\"))"
#guard answers stringName "pick(\"a\" if true else \"b\")" false
#guard answers stringName "pick(\"a\" when true else \"b\")" false
#guard answers ("a::\"a\"\n" ++ stringName) "pick(a)" false
#guard answers ("Id::distinct bool\n" ++ generic "$S/Id") "pick(\"a\"==\"a\")" false
#guard succeeds "f::proc(x:$S/string)->S{return x}" "if f(\"ok\")!=\"ok\"{spin()}"
#guard answers ("Id::distinct int\n" ++ generic "$S/$U/Id") "pick(1)"
#guard through "Id" "$S/int" "Id::distinct int"
#guard through "Id" "$S/Other" "Id::distinct int\nOther::distinct int"
#guard through "[]Id" "$S/[]$E/int" "Id::distinct int"
#guard through "int" "$S/Id" "Id::distinct int"


-- A predicate's default type does not imply that its value is
-- constant. Look at the source expression, including named calls.
def flagName := "Flag::distinct bool\n" ++ generic "$S/Flag"
#guard answers flagName "pick(int(1)==1)" false
#guard answers flagName "pick(bool(true)==bool(true))" false
#guard answers flagName "pick(int(1)<int(2))" false
#guard answers flagName "pick(string(\"a\")==\"a\")" false
#guard answers flagName "pick(!bool(false))" false
#guard answers flagName "pick(bool(true) && true)"
#guard answers flagName "pick(false || bool(true))"
#guard answers flagName "pick(bool(1==1))"
def compared (setup arg : String) (flag := false) :=
  let ds := "Flag::distinct bool\n" ++ generic "$S/Flag"
  let q := "pick(" ++ arg ++ ")"
  answers (ds ++ setup) q flag
#guard compared "f::proc()->int{return 2}" "f()>0"
#guard compared "f::proc()->int{return 2}" "x=(f()==2)"
#guard compared "f::proc()->int{return 2}" "bool(f())" true
#guard compared "f::proc()->bool{return true}" "!f()"
#guard compared "f::proc()->bool{return true}" "f()" true
#guard compared "f::proc()->bool{return true}" "f() && true" true

#guard expect (generic "$S/bool") "n:=1;" "pick(n==1)" false
#guard expect (generic "$S/int") "n:=1;" "pick(x=(n==1))"
#guard expect (generic "$S/bool") "a:=false;" "pick(!a)" false "vet"
#guard succeeds (generic "$S/bool") "if !pick(plus(1)==2){spin()}"
#guard succeeds ("side::proc(n:^int)->int{n^+=1;return n^}\n" ++ generic "$S/bool")
  "n:=0;b:ti.result_type_of(pick(side(&n)>0))=pick(side(&n)>0);if n!=1||!b{spin()}"

def inc := "inc::proc(n:int)->int{return n+1}\n"
def callback := inc ++ generic "$F/proc(x:$V)->$R"
#guard expect callback "" "pick(inc)" false
#guard succeeds callback "if !pick(inc){spin()}" "vet"
#guard expect (constrained "R==int && V==int" callback) "" "pick(inc)" false
#guard expect (constrained "R==bool" callback) "" "pick(inc)"
#guard expect (inc ++ generic "$F/proc(x:$V)->bool") "" "pick(inc)"

-- The projected type remains visible in ordinary results, later
-- arguments and the body. A header can be reviewed without a call.
def first := "first::proc(a:$S/[]$E)->E{return a[0]}\n"
#guard succeeds first "a:=[2]int{42,3};v:ti.result_type_of(first(a[:]))=first(a[:]);if v!=42{spin()}"
#guard succeeds first "a:=[1]bool{true};if !first(a[:]){spin()}" "run"
#guard succeeds "last::proc(a:$S/[]$E,x:E)->E{return x}" "a:[]int;if last(a,42)!=42{spin()}"
#guard succeeds "f::proc(a:$S/[]$E)->S{return a}" "a:[]int;b:=f(a);if len(b)!=0{spin()}"
#guard localBinders "f::proc(a:$S/[]$E)->E{return a[0]}" == some ["a","$S/[]$E","$E"]
#guard localBinders "f::proc(m:$M/map[$K]$E){}" == some ["m","$M/map[$K]$E","$K","$E"]
open MixedGroupCases (sleep)
#guard sleep first
#guard sleep "f::proc(a,b:$T)->T{return a}"
#guard sleep "f::proc(a:$T,b:T)->T{return b}"
#guard sleep "f::proc(m:map[$K]K){}"
#guard !sleep "f::proc(a:$S/Nope){}"

def front := "front::proc(a:$S/[2]$E)->E{return a[0]}\n"
#guard Jobs.out (input front "n:=#run front([2]int{42,7});if n!=42{spin()}") == Jobs.expected [42]
#guard Jobs.out (input front "n:ti.result_type_of(front([2]int{20,8}))=#run front([2]int{21,7});if n!=21{spin()}" "vet") == Jobs.expected [21]
#guard succeeds front "n:=front([2]int{42,7});if n!=42{spin()}"

-- The diagnostic belongs on the repeated name, including the
-- inner binder of a constrained type. A result introduces no type.
#guard badAt "f::proc(a:$S/[]$S){}" "" "S"
#guard badAt "f::proc(a:$T,b:$T){}" "" "T" "program-odin" "vet"
#guard badAt "f::proc(a:$T)->$T{return a}" "" "T"
#guard badAt "f::proc(a:$T)->(r:[]$V){return {}}" "" "V"
#guard badAt "f::proc(m:map[$K]$K){}" "" "K"
#guard badAt "f::proc(m:$S/map[$K]$K){}" "" "K"
#guard badAt "f::proc(a:$S/[]$E,b:$E){}" "" "E" "program-odin" "run"
#guard badAt "f::proc(a:$T,T:int){}" "" "T"
#guard badAt "f::proc(T:int,a:$T){}" "" "T"
#guard badAt "f::proc($T:typeid,a:$T){}" "" "T"
#guard badAt "f::proc(a:$S/[]$E)->(E:int){return 0}" "" "E"

end Production.Standard.General.Source.Raw.Tests.SpecializedGroupCases
