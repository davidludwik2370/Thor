import P3GeneralSourceGroupCases
import P3GeneralSourceInstanceRunCases

namespace Production.Standard.General.Source.Raw.Tests.CallbackCases
open PartC RequestTests Request ProbeRunCases
open GroupCases (groupHead)
open InstanceCases (tally zero)
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 36000

def direct := groupHead ++ "apply::proc(f:proc(z:int)->int)->int{return f(z=41)}" ++ "\n"
def resultDefault := groupHead ++
  "apply::proc(f:proc(z:int)->int,$R:typeid=ti.result_type_of(f(z=1)))->R{return f(z=41)}" ++ "\n"

-- The expected signature determines the provider. Declaration order
-- and the name by which the group was imported do not break ties.
def answer (src call : String) (expected := "42") (cmd := "build") :=
  InstanceCases.evaluate src call expected cmd
def reversed := direct.replace "integer,boolean" "boolean,integer"
def flag := groupHead ++ "flag::proc(f:proc(bool)->bool)->bool{return f(false)}" ++ "\n"
def wrongLabel := direct.replace "f(z=41)" "f(x=41)"
def wrongType := direct.replace "z:int" "z:f64"
def wrongOut := direct.replace "z:int)->int" "z:int)->bool"
def untyped := direct.replace "proc(z:int)->int" "$F"
def aliased := direct ++ "family::pick\naccept::apply\n"

#guard ProbeCases.result direct "apply(pick)" == ProbeCases.number
#guard ProbeCases.result reversed "apply(pick)" == ProbeCases.number
#guard ProbeCases.result flag "flag(pick)" == some (.native "bool")
#guard ProbeCases.result aliased "accept(f=family)" == ProbeCases.number
#guard ProbeCases.result wrongType "apply(pick)" == none
#guard ProbeCases.result wrongOut "apply(pick)" == none
#guard ProbeCases.result untyped "apply(pick)" == none
#guard ProbeCases.result (direct.replace "boolean}" "missing}") "apply(pick)" == none
#guard answer direct "apply(pick)" == zero
#guard answer reversed "apply(f=pick)" "42" "run" == zero
#guard answer flag "flag(pick)" "true" "vet" == zero
#guard answer aliased "accept(f=family)" == zero
#guard tally direct "x:=apply(pick);y:=apply(integer)" == some 1
#guard tally wrongLabel "x:=apply(pick)" == none
#guard tally wrongType "x:=apply(pick)" == none
#guard tally wrongOut "x:=apply(pick)" == none
#guard tally untyped "x:=apply(pick)" == none
#guard tally (direct.replace "integer,boolean" "integer,missing") "x:=apply(pick)" == none
#guard (Jobs.sample (input wrongLabel "")).isNone
#guard (Jobs.sample (input wrongLabel "x:=apply(pick)")).isNone
#guard badAt (direct.replace "x+1" "false") "x:=apply(pick)" "false"

-- Type defaults read the receiving signature. No callback is
-- executed by the result query. Its named argument is a separate
-- binding from the result parameter and the receiver's operand.
#guard ProbeCases.result resultDefault "apply(pick)" == ProbeCases.number
#guard ProbeCases.result (resultDefault.replace "z=1" "x=1") "apply(pick)" == none
#guard ProbeCases.result resultDefault "apply(R=bool,f=pick)" == none
#guard answer resultDefault "apply(pick)" == zero
#guard answer resultDefault "apply(R=int,f=pick)" == zero
#guard answer resultDefault "apply(pick)" "42" "vet" == zero
#guard succeeds (direct ++ "R::ti.result_type_of(apply(pick))") "v:R=apply(pick);if v!=42{spin()}"
#guard tally resultDefault "a:=apply(pick);b:=apply(integer,R=int)" == some 1
-- When the surrounding type has already been inferred, it is also
-- the context for choosing the group. Neither argument provides a
-- witness for the other when both are unknown.
def inferred := groupHead ++ DependentCases.typed
#guard ProbeCases.result inferred "test(41,pick)" == ProbeCases.number
#guard ProbeCases.result inferred "test(true,pick)" == some (.native "bool")
#guard answer inferred "test(f=pick,x=41)" == zero
#guard answer inferred "test(false,pick)" "true" "run" == zero
#guard tally inferred "i:=test(41,pick);b:=test(false,pick)" == some 2
#guard tally inferred "i:=test(41,pick);b:=test(false,integer)" == none
#guard tally inferred "a:=test(1.5,pick)" == none
def positional := resultDefault.replace "f(z=1)" "f(1)"
#guard answer positional "apply(pick)" == zero
#guard answer positional "apply(f=pick,R=int)" == zero
def two := groupHead ++
  "test::proc(a:proc(y:int)->int,b:proc(t:bool)->bool)->int{if b(t=false){return a(y=41)};return 0}\n"
#guard answer two "test(b=pick,a=pick)" == zero
def forwarded := direct ++ "pass::proc(cb:proc(n:int)->int)->int{return apply(cb)}\n"
#guard answer forwarded "pass(pick)" == zero
#guard tally forwarded "a:=pass(integer);b:=pass(pick)" == some 2
#guard tally (forwarded.replace "f(z=41)" "f(n=41)") "x:=pass(pick)" == none
def both := direct ++ "down::proc(k:int)->int{return k-1}\n"
#guard tally both "a:=apply(pick);b:=apply(down)" == some 2
#guard InstanceCases.run both "a:=apply(pick);b:=apply(down);if a-b!=2{spin()}" == zero

-- An fn can lose purity at a proc boundary. Passing through a second
-- receiver cannot recover that guarantee from the provider identity.
def purePair := groupHead.replace "proc(x:int)->int{return x+1}" "fn(x:int)->int{x+1}"
def pureCall := purePair ++ "apply::fn(f:fn(z:int)->int)->int{f(z=41)}\n"
def losesAtForward := purePair ++
  "ask::proc(f:proc(z:int)->int)->int{return f(z=41)}\n" ++
  "relay::proc(g:fn(y:int)->int)->int{return ask(g)}\n"
#guard answer losesAtForward "relay(integer)" == zero
#guard answer losesAtForward "relay(pick)" == zero
def loosen := direct.replace groupHead purePair
def regain := pureCall ++ "again::proc(cb:proc(n:int)->int)->int{return apply(cb)}\n"
#guard answer pureCall "#run apply(pick)" == Jobs.expected [42]
#guard answer pureCall "#runtime apply(integer)" == zero
#guard ProbeCases.result loosen "apply(pick)" == ProbeCases.number
#guard answer loosen "apply(pick)" == zero
#guard answer loosen "apply(integer)" == zero
#guard (answer loosen "#run apply(integer)").isNone
#guard tally regain "v:=again(integer)" == none
#guard tally (pureCall.replace purePair groupHead) "x:=apply(pick)" == none
#guard tally (pureCall.replace "fn(z:int)" "proc(z:int)") "x:=apply(integer)" == none
#guard (answer direct "#run apply(pick)").isNone
#guard (answer resultDefault "#run apply(integer)").isNone
#guard (answer (pureCall.replace "f(z=41)" "#run f(z=41)") "apply(integer)").isNone

-- A constant callback, unlike an ordinary callback, can supply
-- a direct host invocation. Erasing it cannot erase the read.
#guard (answer InstanceCases.plusMinus "#run apply(41,succ)").isNone
#guard (answer (purePair ++ "apply::proc(f:$F)->int{return #run f(41)}") "apply(integer)").isNone
def fixed := purePair ++ "apply::proc($f:fn(int)->int)->int{return #run f(41)}\n"
#guard answer fixed "apply(integer)" == Jobs.expected [42]
#guard InstanceCases.compiled (input fixed "x:=apply(integer)") == some (1,[1],[[]])
#guard tally fixed "x:=apply(pick)" == none
#guard tally (fixed.replace purePair groupHead) "x:=apply(integer)" == none
#guard tally (fixed ++ "forward::proc(k:fn(int)->int)->int{return apply(k)}")
  "x:=forward(integer)" == none
def marked (src name cmd : String) :=
  let decls := src.replace "integer::" "@(unused) integer::"
  let before := "package main\n" ++ ProbeCases.ti ++ Jobs.helpers ++ decls ++ "\nmain :: proc() {x:=apply("
  let start := before.utf8ByteSize
  let atDecl := ("package main\n" ++ ProbeCases.ti ++ Jobs.helpers ++ "@(unused) ").utf8ByteSize
  Jobs.error (input decls ("x:=apply(" ++ name ++ ")") cmd) ==
    some ⟨"check","attr-unused",("/p/main.thor",start,start+name.utf8ByteSize),
      [("/p/main.thor",atDecl,atDecl+7)]⟩
#guard marked fixed "integer" "build"
#guard marked direct "pick" "vet"
#guard marked direct "integer" "run"

end Production.Standard.General.Source.Raw.Tests.CallbackCases
