import P3GeneralSourceTypeCases

namespace Production.Standard.General.Source.Raw.Tests.ProbeCases
open PartC RequestTests
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def ti := "import ti \"thor:intrinsics\"\n"
def one := "one::proc(x:int)->int { return x }\n"
-- One genuine SDK-shaped input. The formal rule checks tokens and
-- physical provenance separately. Text and line breaks may change.
def stub := "package thor_intrinsics
result_type_of :: proc(call: $T) -> typeid {
  #assert(false, \"type only\")
  return T
}
"
def root := "/src/runtime/intrinsics"
def disk : ThorShipReads.World
  | .binding "/src/runtime/intrinsics" => some (.resolved root)
  | _ => none
def project (src : String) (body := stub) :=
  indexOf [⟨"/p","s.thor",ThorFrontResolve.spelling ("package main\n" ++ src ++ "\n")⟩,
    ⟨root,"intrinsics.thor",ThorFrontResolve.spelling body⟩] disk

def infer (src : String) (name := "Result") := do
  let s ← project src
  let a := Question.answers (← Question.solve s)
  let key ← resolve s a ⟨("/p/s.thor",0,0),name,none,[]⟩
  Types.types s a key.site

#guard infer (ti ++ one ++ "Result :: ti.result_type_of(one(1))") == some (.native "int")
#guard infer (ti ++ one ++ "Result :: ti.result_type_of(one(false))") == none
#guard infer (ti ++ one ++ "Result :: ti.result_type_of(one(1+2))") == some (.native "int")

def result (head call : String) :=
  infer (ti ++ head ++ "\nResult :: ti.result_type_of(" ++ call ++ ")")
def pair := "pair::proc(x:int)->(total:int,valid:bool){return x,true}\n"
def missing := "n::proc() -> (int,bool) {return 0,false}\n"
def named := Ground.aggregate "struct" [("total",.native "int"),("valid",.native "bool")]
def number := some (Ground.native "int")
#guard result pair "pair(0)" == some named
#guard result pair "(pair(0))" == some named
#guard result missing "n()" ==
  some (.aggregate "struct" [("v0",.native "int"),("v1",.native "bool")])
#guard result "f::proc()->(x:int, y:int){return 1,2}" "f()" ==
  some (.aggregate "struct" [("x",.native "int"),("y",.native "int")])
#guard result "f::proc()->(v:[]int){return nil}" "f()" == some (.slice (.native "int"))
#guard result "f::proc()->(v:[3]bool){return {}}" "f()" == some (.fixed 3 (.native "bool"))
#guard result "f::proc(){}" "f()" == none
#guard result one "one" == none
#guard result one "1" == none
#guard result one "one(1),one(2)" == none
#guard result one "one()" == none
#guard result one "one(1,2)" == none
#guard result one "one(unknown)" == none
#guard result one "one(nope())" == none
#guard result one "one(one(false))" == none
#guard result one "one(one(2)+1)" == number
#guard result one "one(one(2)+false)" == none
#guard result one "one(one(2)>1)" == none
#guard result one "one((one(2)))" == number
#guard result one "one(x=2)" == number
#guard result one "one(q=2)" == none
#guard result one "one(x=2,x=3)" == none
#guard result one "one(x=false)" == none
#guard result (one ++ "f :: one\ng :: f") "g(0)" == number
#guard result (one ++ "f :: g\ng :: f") "g(0)" == none
#guard result "f::proc(x:u8)->u8{return x}" "f(255)" == some (.native "u8")
#guard result "f::proc(x:u8)->u8{return x}" "f(256)" == none
#guard result "f::proc(x:u8)->u8{return x}" "f(-1)" == none
#guard result (one ++ "f::proc(x:u8)->u8{return x}") "f(one(1))" == none
def defaults := "f::proc(x:int, y:=false, z:=3)->int {return x+z}"
#guard result defaults "f(1)" == number
#guard result defaults "f(z=2,x=1)" == number
#guard result defaults "f(1,z=2,y=true)" == number
#guard result defaults "f(y=true)" == none
#guard result defaults "f(1,y=2)" == none
#guard result defaults "f(1,z=false)" == none
#guard result defaults "f(x=2,false)" == none
#guard result (pair ++ defaults) "f(pair(1))" == number
#guard result (pair ++ defaults) "f(pair(1),2)" == number
#guard result (pair ++ defaults) "f(pair(1),true)" == none
#guard result (pair ++ defaults) "f(x=pair(1))" == none
def choose := "choose::proc(flag:bool)->proc(int)->int {return one}\n"
#guard result (one ++ choose) "choose(true)(one(1))" == number
#guard result (one ++ choose) "choose(1)(one(1))" == none
#guard result (one ++ choose) "choose(true)(one(false))" == none
#guard result (one ++ choose) "choose(true)()" == none
#guard result (one ++ choose) "one(1)(2)" == none
#guard result (one ++ choose) "one(choose(true))" == none
#guard infer (ti ++ "Result :: ti.result_type_of(f(1))\nA :: int\nf::proc(x:A)->A{return x}") == number
#guard infer (ti ++ "Result :: ti.result_type_of(f(1))\nf::proc(x:Result)->int{return 0}") == none
#guard infer (ti ++ "Result :: ti.result_type_of(f(1))\nf::proc(x:int)->Result{return x}") == none
#guard infer (ti ++ "Result :: ti.result_type_of(f(1))\nf::proc(x:int)->int{return x}\nNext::[2]Result") "Next"
  == some (.fixed 2 (.native "int"))
#guard infer (ti ++ one ++ "Result :: ti.result_type_of(one(1))\nNext :: Result") "Next" == number
#guard infer ("import \"thor:intrinsics\"\n" ++ one ++ "Result::intrinsics.result_type_of(one(1))") == number
#guard infer ("import _ \"thor:intrinsics\" / result_type_of\n" ++ one ++ "Result::result_type_of(one(1))") == number
#guard infer ("import * \"thor:intrinsics\"\n" ++ one ++ "Result::result_type_of(one(1))") == number
#guard infer (one ++ "Result::ti.result_type_of(one(1))") == none
#guard infer (ti ++ one ++ "Result::ti.other(one(1))") == none
#guard infer (one ++ "result_type_of::proc(x:int)->int{return x}\nResult::result_type_of(one(1))") == none
#guard (project ti (stub ++ "extra::proc(){}")).isNone
#guard (project ti (stub.replace "false" "true")).isNone
#guard (project ti (stub.replace "result_type_of" "other")).isNone
#guard (project ti ("// note\n" ++ stub)).isSome
-- Callback labels do not affect signature compatibility, but the
-- query must read them from the callback type visible at this site.
def get := "Pair :: proc(n:int)->(x,y:int)\nget :: proc()->Pair {return nil}\n"
def xy := some (Ground.aggregate "struct" [("x",.native "int"),("y",.native "int")])
#guard result get "get()(2)" == xy
#guard result get "get()(n=2)" == xy
#guard result get "get()(false)" == none
#guard result get "get()(other=2)" == none
#guard infer (ti ++ one ++ "q :: ti.result_type_of\nResult :: q(one(2))") == number
end Production.Standard.General.Source.Raw.Tests.ProbeCases
