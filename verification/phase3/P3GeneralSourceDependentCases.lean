import P3GeneralSourceProbeCases

namespace Production.Standard.General.Source.Raw.Tests.DependentCases
open PartC RequestTests
open ProbeCases (ti pair project number)
def result := ProbeCases.result
def one := ProbeCases.one
def named := ProbeCases.named
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def idT := "id::proc(x:$T)->T{return x}\n"
def simpleDep := "run::proc(x:int,f:proc(int)->int,$R:typeid=ti.result_type_of(f(x)))->R{return f(x)}\n"
def invoke := "apply::proc(x:$T,f:$F,$R:typeid=ti.result_type_of(f(x)))->R{return f(x)}\n"
def work := "Job :: struct { left, right: int }
calculate :: proc(a,b:int) -> (sum, product:int) {return a+b,a*b}
first :: proc(jobs: []$J, callback: $F,
    $Result: typeid = ti.result_type_of(callback(**J{})),
) -> Result { return compress_values(callback(**jobs[0])) }
"
def answer := some (Ground.aggregate "struct" [("sum",.native "int"),("product",.native "int")])
def invokeJob := "first([]Job{{2,3}},calculate)"
#guard result idT "id(1)" == number
#guard result idT "id(true)" == some (.native "bool")
#guard result (one ++ simpleDep) "run(3,one)" == number
#guard result (one ++ invoke) "apply(3,one)" == number
#guard result (pair ++ invoke) "apply(1,pair)" == some named
#guard result (pair ++ invoke) "apply(1,pair,R=bool)" == none
#guard result (one ++ invoke) "apply(x=3,f=one)" == number
#guard result work invokeJob == answer
#guard result work "first([]Job{},calculate)" == answer
#guard result work "calculate(**Job{})" == answer
#guard result work "calculate(**Job{1,2})" == answer
#guard result work "first([]Job{{2,false}},calculate)" == none
#guard result work "first([]Job{{2,3}},calculate,Result=int)" == none

-- Bind generic parameters by structure, then test the complete
-- instantiated type. Equal spellings do not merge nominal types.
def flag := some (Ground.native "bool")
def same := "f::proc(x:$T,y:T)->T{return y}"
def take := "f::proc(xs:[]$T)->T{return xs[0]}"
def distinct := "A::struct{x:int}\nB::struct{x:int}\n"
#guard result same "f(1,2)" == number
#guard result same "f(y=true,x=false)" == flag
#guard result same "f(1,false)" == none
#guard result same "f(1,1,1)" == none
#guard result same "f(int,int)" == none
#guard result same "f(x=true,x=false)" == none
#guard result same "f(y=2,1)" == none
#guard result (distinct ++ same) "f(A{},B{})" == none
#guard (result (distinct ++ same) "f(A{},A{})").isSome
#guard (result (distinct ++ "C::A\n" ++ same) "f(A{},C{})").isSome
#guard result take "f([]int{1})" == number
#guard result take "f([1]int{1})" == none
#guard result take "f([]bool{})" == flag
#guard result take "f([]bool{true,1})" == none
#guard result "f::proc(xs:[2]$T)->T{return xs[0]}" "f([2]int{1,2})" == number
#guard result "f::proc(xs:[2]$T)->T{return xs[0]}" "f([3]int{1,2,3})" == none
#guard result "f::proc(x:$T=42)->T{return x}" "f()" == none
#guard result "f::proc(x:$T=42)->T{return x}" "f(false)" == none
#guard result "f::proc(x:$T,y:int=3)->T{return x}" "f(true)" == flag
#guard result "f::proc(x:$T,y:int=3)->T{return x}" "f(true,false)" == none
#guard result "f::proc(x:$T,y:int=3)->T{return x}" "f(y=1)" == none
#guard result "f::proc(x:$T,y:int=3)->T{return x}" "f(1,y=3)" == number
-- Ordinary type defaults aren't Thor's extension, even if the
-- parameter could be filled in without consulting the default.
def bare := "pick::proc(x:$T,$R:typeid=T)->R{return R(x)}"
#guard result bare "pick(true)" == none
#guard result bare "pick(1,R=int)" == none
#guard result (bare.replace "typeid=T" "typeid=int") "pick(1)" == none
#guard result (bare.replace "typeid=T" "typeid=[]T") "pick(1)" == none
def scalarDep := one ++ "pick::proc(x:$T,cb:$F,$R:typeid=ti.result_type_of(cb(x)))->R{return cb(x)}"
#guard result scalarDep "pick(1,one)" == number
-- Supplying R can skip computing the default, but cannot turn
-- non-call syntax into an application of the earlier callback.
#guard result (scalarDep.replace "of(cb(x))" "of(((cb(x))))") "pick(1,one,R=int)" == number
#guard result (scalarDep.replace "of(cb(x))" "of(cb(x) when true else cb(x))") "pick(1,one,R=int)" == none
#guard result (scalarDep.replace "of(cb(x))" "of(..cb(x))") "pick(1,one,R=int)" == none
#guard result scalarDep "pick(1,one,bool)" == none
#guard result scalarDep "pick(1,one,R=int)" == number
#guard result scalarDep "pick(R=int,cb=one,x=1)" == number
#guard result scalarDep "pick(x=1,cb=one,Unknown=int)" == none
#guard result scalarDep "pick(1,one,true)" == none
#guard result scalarDep "pick(1,one,x=int)" == none
#guard result scalarDep "pick(1,one,R=int,R=bool)" == none
#guard result scalarDep "pick(1,one,R=unknown)" == none
#guard result scalarDep "pick(1,one,R=[]int)" == none
#guard result (scalarDep ++ "\nother::pick") "other(1,one)" == number
#guard result (scalarDep ++ "\nother::pick") "pick(other(1,one,R=int),one)" == number
#guard result "f::proc($T:typeid,x:T)->T{return x}" "f(int,3)" == number
#guard result "f::proc($T:typeid,x:T)->T{return x}" "f(x=true,T=bool)" == none
#guard result "f::proc($T:typeid,x:T)->T{return x}" "f(T=bool,x=true)" == none
#guard result "f::proc($T:typeid,x:T)->T{return x}" "f(bool,x=true)" == flag
#guard result "f::proc($T:typeid,x:T)->T{return x}" "f(x=2)" == none
#guard result "f::proc($T:typeid,x:T)->T{return x}" "f(bool,2)" == none
#guard result "f::proc($T:typeid,x:T)->T{return x}" "f(1,1)" == none

-- The next query uses the chosen type of the first. A valid
-- override can change labels. Only the projection in the later
-- default can see that change.
def chain := pair ++ one ++ "Renamed::struct{n:int,b:bool}\n" ++
  "f::proc(x:int,p:$P,cb:$F,$A:typeid=ti.result_type_of(p(x)),$B:typeid=ti.result_type_of(cb(A{}.n)))->B{return {}}"
#guard result chain "f(1,pair,one)" == none
#guard result chain "f(1,pair,one,Renamed)" == number
#guard result chain "f(cb=one,p=pair,A=Renamed,x=1)" == number
#guard result chain "f(1,pair,one,A=int)" == none
#guard result chain "f(1,pair,one,A=Renamed,B=bool)" == none
#guard result (chain.replace "A{}.n" "A{}.total") "f(1,pair,one)" == number
#guard result (chain.replace "A{}.n" "A{}.total") "f(1,pair,one,A=Renamed)" == none
#guard result "f::proc($A:typeid=B,$B:typeid=int)->A{return {}}" "f()" == none
#guard result "f::proc($A:typeid=A)->A{return {}}" "f()" == none
#guard result "f::proc(x:int,$A:typeid=x)->A{return {}}" "f(1)" == none
#guard result "f::proc($A:typeid=1)->A{return {}}" "f()" == none
#guard result "f::proc($A:typeid=int,$A:typeid=bool)->A{return {}}" "f()" == none
#guard result "f::proc(x:$T,$T:typeid=int)->T{return {}}" "f(1)" == none
#guard result "f::proc(x:$T,$R:typeid=T)->R{return {}} where T == int" "f(true)" == none

-- A query validates the invoked signature, never the implementation.
-- Distinguish which callback supplies metadata when type keys agree.
def compose := "compose::proc(x:$T,f:$F,g:$G,$R:typeid=ti.result_type_of(g(f(x))))->R{return g(f(x))}\n"
def flip := "flip::proc(b:bool)->bool{return !b}\n"
def pos := "pos::proc(x:int)->bool{return x>0}\n"
def neg := "neg::proc(b:bool)->int{return 0}\n"
def alt := "alt::proc(x:int)->(a:int,b:bool){return x,false}\n"
def bundle := one ++ pos ++ neg ++ flip ++ compose
#guard result bundle "compose(1,one,pos)" == flag
#guard result bundle "compose(1,pos,neg)" == number
#guard result bundle "compose(g=neg,f=pos,x=1)" == number
#guard result bundle "compose(1,pos,one)" == none
#guard result bundle "compose(true,flip,pos)" == none
#guard result bundle "compose(false,flip,neg)" == number
#guard result (bundle ++ "sink::proc(x:bool){}") "compose(1,pos,sink)" == none
#guard result (bundle ++ "extra::proc(x:int,y:=2)->int{return x+y}") "compose(1,extra,pos)" == flag
#guard result (flip ++ simpleDep) "run(3,flip)" == none
#guard result (one ++ simpleDep) "run(3,one,R=1)" == none
#guard result (one ++ simpleDep) "run(3,one,R=one)" == none
#guard result (one ++ simpleDep) "run(3,one,R=int)" == number
#guard result (one ++ simpleDep) "run(3,one,int)" == number
#guard result (pair ++ invoke ++ alt) "apply(3,pair)" == some named
#guard result (pair ++ invoke ++ alt) "apply(3,alt)" ==
  some (.aggregate "struct" [("a",.native "int"),("b",.native "bool")])
#guard result (pair ++ invoke ++ alt) "apply(3,alt,R=int)" == none
#guard result (one ++ invoke ++ "other::one") "apply(2,other)" == number
#guard result (one ++ invoke) "apply(false,one)" == none
#guard result (one ++ invoke) "apply(3,one())" == none
#guard result (one ++ invoke) "apply(3,one(3))" == none
#guard result (one ++ invoke) "apply(3,proc(int)->int)" == none
#guard result (one ++ invoke) "apply(3,unknown)" == none
#guard result (one ++ invoke) "apply(3,one,R=false)" == none
#guard result (one ++ invoke) "apply(3,one,R=one)" == none
#guard result (one ++ invoke) "apply(3,one,unknown)" == none
#guard result (one ++ invoke) "apply(3,one,R=one(4))" == none

def typed := "test::proc(x:$T,f:proc(n:T)->T,$R:typeid=ti.result_type_of(f(n=x)))->R{return f(x)}\n"
#guard result (typed ++ one) "test(3,one)" == number
#guard result (typed ++ pos) "test(3,pos)" == none
#guard result (typed ++ flip) "test(true,flip)" == flag
#guard result (typed ++ one) "test(true,one)" == none
#guard result (typed.replace "n=x" "x=x" ++ one) "test(3,one)" == none
#guard result (typed.replace "n=x" "x=x" ++ one) "test(3,one,R=int)" == number
#guard result (typed ++ "wrong::proc(x,y:int)->int{return x+y}") "test(3,wrong)" == none
#guard result (typed ++ "wrong::proc(x:int)->(int,bool){return x,false}") "test(3,wrong)" == none
def nestedType := "f::proc(cb:proc($T)->$U,x:T)->U{return cb(x)}\n"
#guard result (nestedType ++ pos) "f(pos,3)" == flag
#guard result (nestedType ++ pos) "f(pos,true)" == none
#guard result (nestedType ++ one) "f(one,1)" == number
#guard result (nestedType ++ flip) "f(flip,true)" == flag
#guard result (nestedType ++ pair) "f(pair,1)" == none

-- Names in an operand projection are fields, even if a type parameter
-- or package-level binding shares the spelling.
def shadow := "T::f64\nBox::struct{T:int}\n" ++ one ++ invoke
#guard result (shadow.replace "f(x)" "f(T{})") "apply(4,one)" == number
#guard result (shadow.replace "f(x)" "f(T{}.T)") "apply(Box{1},one)" == number
#guard result (shadow.replace "f(x)" "f(T{}.bad)") "apply(Box{1},one)" == none
#guard result (shadow.replace "f(x)" "f(x.T)") "apply(Box{1},one)" == number
#guard result (shadow.replace "f(x)" "f(T{}.T)") "apply(Box{true},one)" == none
#guard result ("T::bool\n" ++ scalarDep) "pick(2,one)" == number
#guard result ("T::bool\n" ++ scalarDep) "pick(2,one,R=T)" == none

-- Width belongs to the argument expression. Multi-output calls and
-- explicit field expansion supply several slots pre-conversion.
def spreadWork := "Job::struct{count:int,flag:bool}\n" ++
  "check::proc(n:int,b:bool)->bool{return b}\n" ++
  "feed::proc(jobs:[]$J,f:$F,$R:typeid=ti.result_type_of(f(**J{})))->R{return f(**jobs[0])}\n"
#guard result spreadWork "feed([]Job{{3,true}},check)" == flag
#guard result spreadWork "feed(f=check,jobs=[]Job{{flag=true,count=2}})" == flag
#guard result spreadWork "feed(f=check,jobs=[]Job{{2,false}})" == flag
#guard result spreadWork "feed([]Job{{3}},check)" == none
#guard result spreadWork "feed([]Job{{3,true,4}},check)" == none
#guard result spreadWork "feed([]Job{{3,false}},check,jobs=[]Job{})" == none
#guard result spreadWork "feed([]Job{{count=true}},check)" == none
#guard result spreadWork "feed([]Job{{count=1,count=1}},check)" == none
#guard result spreadWork "feed([]Job{{n=1}},check)" == none
#guard result spreadWork "feed([]Job{{true,3}},check)" == none
#guard result spreadWork "feed([]Job{{3,5}},check)" == none
#guard result spreadWork "feed([]Job{{3,true}},check,Result=bool)" == none
#guard result (spreadWork.replace "count:int,flag:bool" "flag:bool,count:int")
  "feed([]Job{{true,3}},check)" == none
#guard result (spreadWork.replace "n:int,b:bool" "b:bool,n:int") "feed([]Job{},check)" == none
#guard result (spreadWork.replace "f(**J{})" "f(J{})") "feed([]Job{},check)" == none
#guard result (spreadWork.replace "f(**J{})" "**J{}") "feed([]Job{},check)" == none
#guard result (spreadWork ++ "Alias::Job") "feed([]Alias{{2,false}},check)" == flag
#guard result (spreadWork ++ "New::struct{left:int,valid:bool}") "feed([]New{},check)" == flag
#guard result (spreadWork ++ "New::struct{number:bool,valid:bool}") "feed([]New{},check)" == none
#guard result (work ++ "Alias::calculate\n") "first(callback=Alias,jobs=[]Job{{7,8}})" == answer
#guard result (work ++ "get::proc()->proc(x,y:int)->(left,right:int){return calculate}\n")
    "first([]Job{},get())" == some (.aggregate "struct" [("left",.native "int"),("right",.native "int")])
def mixed := "f::proc(x:$T,b:bool)->T{return x}"
#guard result (pair ++ mixed) "f(pair(2))" == number
#guard result (pair ++ mixed) "f(pair(2),R=int)" == none
#guard result (pair ++ mixed) "f(x=pair(2))" == none
#guard result (pair ++ mixed) "f(pair(2),b=false)" == none
#guard result (pair ++ mixed) "f(pair(2),false)" == none
#guard result (pair ++ mixed) "f(2,pair(3))" == none

-- Check known true, known false and missing information separately.
-- Candidate selection can only consume the first of these.
def constrained (test : String) (args := "2") (before := "") :=
  result (before ++ "f::proc(x:$T)->T where " ++ test ++ " {return x}") ("f(" ++ args ++ ")")
#guard constrained "T == int" == number
#guard constrained "T == bool" == none
#guard constrained "T != bool" == number
#guard constrained "T in [bool,int]" == number
#guard constrained "T in [int,int]" == number
#guard constrained "T in [bool]" == none
#guard constrained "T in []" == none
#guard constrained "T not_in []" == number
#guard constrained "T not_in [bool,u8]" == number
#guard constrained "T not_in [int,bool]" == none
def constrainedQuery := "f::proc(x:$T,cb:$F,$R:typeid=ti.result_type_of(cb(x)))->R where T in [int,bool] && R == T {return cb(x)}"
#guard result (one ++ constrainedQuery) "f(2,one)" == number
#guard result (pos ++ constrainedQuery) "f(2,pos)" == none
#guard result (pos ++ constrainedQuery.replace "R == T" "R == bool") "f(2,pos,R=bool)" == flag
#guard constrained "T == bool || T in [int]" == number
#guard constrained "!(T not_in [int])" == number
#guard constrained "T in [int,bool], T != u8" == number
#guard constrained "T in [int,bool], T != int" == none
#guard constrained "T in [int,3]" == none
#guard constrained "T not_in [1]" == none
#guard constrained "T in [int,missing]" == none
#guard constrained "x in [int]" == none
#guard constrained "x == 2" == none
#guard constrained "T == bool" "true" == flag
#guard constrained "T in [Alias]" "2" "Alias::int\n" == number
#guard constrained "T in [New]" "2" "New::distinct int\n" == none
#guard constrained "T not_in [New]" "2" "New::distinct int\n" == number
#guard constrained "T in [bool] && 2 in [1,2]" "true" == flag
#guard constrained "T in [bool] && 2 in [1,3]" "true" == none
#guard constrained "T in [bool] && 2 in [int,2]" "true" == none
#guard constrained "T in [int] || missing" == none
#guard constrained "T == T" "true" "T::int\n" == flag
#guard result "f::fn(x:$T)->T where T in [int] {x}" "f(1)" == number
#guard result "f::fn(x:$T)->T where T in [int] {x}" "f(true)" == none

-- The independent lexical cursor must find the same procedure
-- binders later in the body. A package alias called T cannot win.
def localBinders (source : String) : Option (List String) := do
  let s ← exampleOf ("T::bool\n" ++ source)
  let a := Question.answers (← Question.solve s)
  let k ← resolve s a ⟨("/p/s.thor",0,0),"f",none,[]⟩
  let d ← declared s a k.site
  let bs ← procedureFrame d.unit d.value
  bs.earlier.mapM fun (e : Names.Entry) => ThorFrontLex.decode (ThorIndexRoute.field d.unit.file.raw e.site.2)
#guard localBinders "f::proc(x:$T,$R:typeid=T)->R{return x}" == some ["x","$R","$T"]
#guard localBinders "f::proc(x:[]$T,y:T)->(z:T){return y}" == some ["x","y","z","$T"]
#guard localBinders "f::proc(cb:proc($T)->$U,x:T)->U{return cb(x)}" == some ["cb","x","$T","$U"]
#guard localBinders "f::proc(a,b:$T)->T{return b}" == some ["a","b","$T"]
#guard localBinders "f::proc(m:map[$K]K)->int{return 1}" == some ["m","$K"]
-- A lexical cursor reports the first occurrence even on an invalid
-- header. SpecializedGroupCases checks rejection of both forms.
#guard localBinders "f::proc(a,b:$T)->$T{return b}" == some ["a","b","$T"]
#guard localBinders "f::proc(m:map[$K]$K)->int{return 1}" == some ["m","$K"]
#guard localBinders "f::proc(x:int)->int{return x}" == some ["x"]

def replaced (fields : String) (args := "apply(1,pair,R=Other)") :=
  result (pair ++ invoke ++ "Other::struct{" ++ fields ++ "}\n") args
#guard (replaced "first:int,second:bool").isSome
#guard (replaced "first:int,second:bool" "apply(1,pair,Other)").isSome
#guard (replaced "first:int,second:bool" "apply(f=pair,R=Other,x=2)").isSome
#guard replaced "first:bool,second:int" == none
#guard replaced "first:int" == none
#guard replaced "first:int,second:bool,z:int" == none
#guard replaced "first:int,second:int" == none
#guard replaced "first:int,first:bool" == none
#guard result (invoke ++ "nop::proc(i:int){}") "apply(1,nop,R=int)" == none
#guard result (invoke ++ "zero::proc()->int{return 1}") "apply(1,zero)" == none
#guard result (invoke ++ "D::distinct int\n" ++ one) "apply(1,one,R=D)" == none
#guard result (invoke ++ "Alias::int\n" ++ one) "apply(1,one,R=Alias)" == number
#guard result (invoke ++ "other::proc(v:int)->bool{return true}") "apply(1,other,R=int)" == none
#guard result ("q::ti.result_type_of\n" ++ invoke.replace "ti.result_type_of" "q" ++ one)
  "apply(1,one)" == number

end Production.Standard.General.Source.Raw.Tests.DependentCases
