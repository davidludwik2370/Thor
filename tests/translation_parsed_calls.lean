import ThorParsedInvocation
namespace CallCheck
open ThorParsedInvocation
open ThorInput (word)
open ThorParsedHost (cold)
open ThorParsedLink (session link activate)
open ThorParsedRegion (assemble)
open ThorCompositionPilot (World)
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
def rt : ThorHelperCode.Runtime := ⟨4,fun _ => 4,ThorHelperCode.localSchedule⟩
def lib : ThorValues.MathPow := fun _ _ _ => 0
def settings : ThorParsedJobs.Settings := ⟨⟨.normal,false,[1],[1],[],[],2⟩,{},[],{limit := 2048}⟩
def input (s : String) : ThorFrontDiscovery.Image :=
  { disk := [⟨"in","main.thor",word ("package main\n" ++ s ++ "\n")⟩],system := "darwin",arch := "arm64" }
def initial : World := {state := {memory := {heap := {live := []},cells := []}}}
def observe (s : String) (n := 18) (name := "probe") : Option (List Int) := do
  let img := input s
  let a ← meaning img "in" [] 128 128 settings name rt lib initial
  let b ← execute img "in" [] 128 128 settings cold name rt lib initial
  let .ok w vs := a n n | none
  let .ok z xs := b n n | none
  guard (vs == xs && w.state.events == z.state.events)
  return xs.flatMap ThorExpressions.Value.cells
def sample (defs result : String) := defs ++ "\nprobe :: proc()->int { " ++ result ++ " }\nmain :: proc(){}"
def inc := "inc :: proc(a:int) -> int{return a+1}"
def via := inc ++ "\napply :: proc(x:int,f:proc(int)->int)->int{return f(x)}"
def plus := "plus :: proc(a:int,b:int=3) -> int{return a+b}"
def twice := "twice :: proc(x: $T)->T{return x+x}"
def factorial := "fact :: proc(x:int)->int{if x<2 {return 1}; return x*fact(x-1)}"
def dbl := "dbl :: proc(a:int)->int{return 2*a}"
def relay := via ++ "\nrelay :: proc(f:proc(int)->int,y:int)->int{return apply(f=f,x=y)}"
def lift := "apply ::proc(x:int,f:=proc(a:int)->int{return a+a})->int{return f(x)}"
def edits := inc ++ "\n" ++ dbl
def runaway := "again ::proc(a:int)->int{return again(a)}"
def specialize := "one ::proc(x:$T)->int{return 1}"
def fnRun := "six :: fn(x:int)->int{x*3}"
def recursiveDefault := "id :: proc(x:$T)->T{return x}\napply ::proc(x:$T,f:=proc(a:T)->T{y:=id(a);return y+y})->T{return f(x)}"
def short (s : String) (n : Nat) : Bool := Id.run do
  let some a := meaning (input s) "in" [] 128 128 settings "probe" rt lib initial | return false
  let some b := execute (input s) "in" [] 128 128 settings cold "probe" rt lib initial | return false
  let .leave 4 w := a n n | return false
  let .leave 4 z := b n n | return false
  return w.state.events == z.state.events

#guard observe (sample inc "return inc(2)") == some [3]
#guard observe (sample via "return apply(2,inc)") == some [3]
#guard observe (sample relay "return relay(inc,2)") == some [3]
#guard observe (sample (via ++ "\n" ++ dbl) "f:=inc; f=dbl; return apply(5,f)") == some [10]
#guard observe (sample edits "f:=inc; f=dbl; return f(5)") == some [10]
#guard observe (sample edits "f:=inc; if true {f=dbl}; return f(5)") == some [10]
#guard observe (sample edits "f:=inc; if false {f=dbl}; return f(5)") == some [6]
#guard observe (sample plus "return plus(3)") == some [6]
#guard observe (sample plus "return plus(1)+plus(2,b=5)") == some [11]
#guard observe (sample "digits :: proc(a:int,b:int)->int{return 10*a+b}" "return digits(b=1,a=3)") == some [31]
#guard observe (sample lift "return apply(2)") == some [4]
#guard observe (sample (lift ++ "\n" ++ inc) "return apply(2,inc)") == some [3]
#guard observe (sample recursiveDefault "return apply(3)") == some [6]
#guard observe (sample twice "return twice(4)") == some [8]
#guard observe (sample specialize "return one(2)+one(true)") == some [2]
#guard observe (sample fnRun "return #run six(2)") == some [6]
#guard observe (sample factorial "return fact(5)") == some [120]
#guard short (sample factorial "return fact(5)") 2
#guard short (sample runaway "return again(2)") 3
#guard short (sample runaway "return again(2)") 7
#guard observe (sample "pair ::proc(x:int)->(int,int){return x,x+1}" "a,b:=pair(4); return a*10+b") == some [45]

def verified (s : String) := (load true (input s) "in" [] 128 128 settings cold "probe").isSome
#guard !verified (sample via "return inc(2)")
#guard !verified (sample inc "return inc(true)")
#guard !verified (sample plus "return plus(a=1,a=2)")
#guard !verified (sample "empty ::proc()->int{}" "return missing()")
#guard !verified (sample via "return apply(2,unknown)")
#guard !verified (sample via "return apply(2,nil)")
#guard (load true (input (sample inc "return inc(2)")) "in" [] 128 128
  {settings with settings.word := .w32} cold "probe").isNone
#guard (load true (input (sample inc "return inc(2)")) "in" [] 128 128 settings cold "inc").isNone
#guard (load true (input (sample inc "return inc(2)")) "in" [] 0 128 settings cold "probe").isNone

open ThorInvokePlan
def ty := ThorParsedConstant.int
def call : Call := ⟨⟨1,2,3⟩,.indirect ty,⟨[ty],[ty],false,0,0,[]⟩,[⟨"x",ty,.required⟩],[],[]⟩
#guard (ThorParsedCalls.checked 0 call).isNone
#guard select (.indirect ty) [vacant ty] == none
#guard (ThorParsedCalls.checked 0 {call with formals := [⟨"x",ty,.automatic .whole⟩]}).isNone
#guard (ThorParsedCalls.checked 0 {call with formals := [⟨"x",ty,.callerDefault .whole⟩]}).isNone
#guard (ThorParsedCalls.checked 0 {call with formals := [⟨"x",ty,.callerDefault .whole⟩], original := [(.whole,⟨ty,[3]⟩)]}).isSome
#guard (ThorParsedLink.snapshot [] [(⟨0,0,3⟩,.residual)]).isNone
end CallCheck
