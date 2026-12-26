import P3GeneralSourceIndexedQueryCases

namespace Production.Standard.General.Source.Raw.Tests.LiteralCases
open PartC RequestTests ProbeRunCases
open ExaminedCases (ask)
open DependentRequestCases (mainCalls query observed)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 40000000

def localType (call : String) := "x:" ++ ask call ++ "=42;if x!=42{spin()}"

def lit := "(proc(x:int)->int{return x})(2)"
def looping := "(proc(n:int)->int{spin();return n})(bottom())"
def wrong := "(proc(n:int)->int{return false})(1)"
def captured := "(proc(x:int)->int{return x+env})(2)"
def pair := "(proc()->(v:int,b:bool){return 1,true})()"
def uses (a : String) := "q:" ++ ask a ++ "=42"
def aliasFor (call : String) := "Result::" ++ ask call ++ "\n"
def head := "read::proc(v:" ++ ask looping ++ ")->int{return v}\n"
def experiment (call : String) := DependentRequestCases.observed (query slow call)

-- Every type-only literal has a signature and a checked body, but
-- neither the call nor evaluation of its arguments is scheduled here.
#guard succeeds slow (localType lit)
#guard succeeds slow (localType looping) "build"
#guard succeeds slow (localType looping) "run"
#guard succeeds slow (localType looping) "vet"
#guard mainCalls (input slow (uses looping)) == some 0
#guard succeeds slow (localType "(fn(x:int)->int{x})(1)")
#guard succeeds slow (localType "((proc(z:int)->int{return z}))(z=3)")
#guard succeeds slow (localType "plus((proc(x:int)->int{return x})(1))")
#guard succeeds slow (localType "(proc(x:int)->int{return x})(plus(1))")
#guard succeeds slow (localType "(proc(x:int)->int{return x})(#run bottom())")
#guard succeeds slow (localType ("plus(" ++ lit ++ "," ++ looping ++ ")"))
#guard succeeds slow (uses lit ++ ";" ++ localType looping)
#guard succeeds slow ("x:=false;" ++ uses lit)
#guard succeeds slow ("x:=false;" ++ uses "(proc(x:int)->int{return x})(1)")
#guard succeeds slow ("R::" ++ ask lit ++ ";q:R=2")
#guard succeeds (slow ++ aliasFor lit) "x:Result=42"
#guard succeeds (slow ++ head) "v:=read(7);if v!=7{spin()}"
#guard succeeds (slow ++ "when false {" ++ aliasFor wrong ++ "}\n") (uses lit)
#guard experiment lit == some (.native "int")
#guard experiment pair == some (.aggregate "struct" [("v",.native "int"),("b",.native "bool")])
#guard experiment "(proc()->bool{return true})()" == some (.native "bool")
#guard experiment "(proc()->int{return 1})(false)" == none
#guard experiment "(proc(x:int)->int{return x})(z=3)" == none

-- A parseable literal may fail body checking. A result interface by
-- itself cannot authorize a successful program, even if never called.
#guard badAt slow (uses wrong) "false"
#guard badAt (slow ++ aliasFor wrong) "" "false"
#guard openCase slow (uses "(proc(x:int)->int{return missing})(1)")
#guard openCase slow (uses "(proc(x:int)->int{x:=2})(1)")
#guard openCase slow ("env:=1;" ++ uses captured)
#guard openCase (slow ++ "env::1\n") ("env:=2;" ++ uses captured)
#guard badAt slow (uses "(proc(k:int)->int{return k})(false)") "false"
#guard badAt slow (uses "plus((proc(k:int)->int{return k})(false))") "false"
#guard badAt slow (uses "(proc(k:int)->int{return k})(false)") "false" "program-odin" "vet"
#guard badAt slow (uses "(proc(x:int)->int{return x})(z=3)") (ask "(proc(x:int)->int{return x})(z=3)") "call-query"
#guard badAt slow (uses wrong) "false" "program-odin" "vet"
#guard badAt slow (uses wrong) "false" "program-odin" "run"

-- The same return rule checks named and anonymous bodies. Unknown
-- input, missing bodies and unplaced packs provide no scalar conflict.
#guard badAt "f::proc()->int{return false}" "" "false"
#guard badAt "f::proc()->int{return (false)}" "" "(false)"
#guard badAt "f::proc()->int{flag:=false;return flag}" "" "flag"
#guard badAt "f::fn()->int{false}" "" "false"
#guard badAt "f::proc()->(v:int){return true}" "" "true"
#guard badAt "f::proc()->(int,bool){return 1,2}" "" "2"
#guard badAt "f::proc()->(a:int,b:bool){return true,false}" "" "true"
#guard badAt "f::proc()->bool{return plus(1)}" "" "plus(1)"
#guard succeeds "f::proc()->bool{return true}" ""
#guard succeeds "f::proc()->(int,bool){return 1,true}" ""
#guard succeeds "f::proc()->(v:int){v=3;return}" ""
#guard succeeds "f::proc()->(v:int){return 4}" ""
#guard openCase "f::proc()->int{return missing}" ""
#guard openCase "f::proc()->int{return nonexistent(1)}" ""
#guard openCase "f::proc()->int{when true{return missing}else{return false}}" ""

-- Only active anonymous bodies add review obligations. The private
-- sites never change the exported names or actual entry call graph.
def anonymous (src stmt : String) := do
  let (s,_) ← DependentRequestCases.loaded (input src stmt)
  let a := Question.answers (← Question.solve s)
  let sites ← Check.active s a
  return (sites.filter (fun p => !((declarations s).contains p))).length

#guard anonymous slow (uses lit) == some 1
#guard anonymous slow (uses lit ++ ";" ++ localType looping) == some 2
#guard anonymous slow (localType ("plus(" ++ lit ++ "," ++ lit ++ ")")) == some 2
#guard anonymous ("when true {" ++ aliasFor lit ++ "}\n") "" == some 1
#guard anonymous ("when false {" ++ aliasFor lit ++ "}\n") "" == some 0
#guard anonymous slow "when false {x:ti.result_type_of((proc()->int{return false})())=1}" == some 0
#guard Request.api (input slow (uses lit)) == Request.api (input slow "")
#guard (Request.api (input slow (uses lit))).isSome
#guard succeeds slow "when false {x:ti.result_type_of((proc()->int{return false})())=1}"
#guard badAt slow (uses lit ++ ";" ++ localType wrong) "false"
#guard badAt slow (localType ("plus(" ++ lit ++ "," ++ wrong ++ ")")) "false"
#guard !succeeds slow (uses "(proc(x:int)->int{return x})(missing)")
#guard !succeeds slow (uses "(proc(x:int)->int{return x})()")
#guard !succeeds slow (uses "(proc(x:int)->int{return x})(2,3)")
#guard !succeeds slow (uses "(proc(x:int)->int{return x})(1")
#guard !succeeds slow (uses "(proc(x:int)->int{return x})(1) +")

-- A comprehension is represented by a parser wrapper. It introduces
-- no separate procedure obligation and still sees the enclosing input.
def gather := "s~:=[i*n for i in 1..<4]"
def gathered := "(proc(n:int)->int{" ++ gather ++ ";return len(s)})(4)"
#guard anonymous slow ("n:=3;" ++ gather) == some 0
#guard anonymous slow (uses gathered) == some 1
#guard succeeds slow (uses gathered) "build"
#guard succeeds slow (uses gathered) "vet"
#guard succeeds slow ("n:=3;" ++ gather ++ ";if s[0]!=3{spin()}") "run"

end Production.Standard.General.Source.Raw.Tests.LiteralCases
