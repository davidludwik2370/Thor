import P3GeneralSourceInstanceCases

namespace Production.Standard.General.Source.Raw.Tests.InstanceRunCases
open InstanceCases
open DependentCases (invoke idT)
open ProbeRunCases (input)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 14000000

-- Only a known pure callback can be passed into a compile-time
-- application. Keep the ordinary proc fixtures for runtime calls.
def purePair := "@private " ++ invoke ++
  "succ::fn(x:int)->int{x+1}\npred::fn(x:int)->int{x-1}\n"
def pureForward := "@private " ++ invoke ++
  "@private outer::proc(x:$T,f:fn(z:T)->T)->T{return apply(x,f)}\ninc::fn(x:int)->int{x+1}\n"
def increment := "inc::fn(x:int,y:int=1)->int{x+y}\n"

-- Invocation, forwarding, explicit and implicit type arguments share
-- one call rule. Compare actual execution and host receipts as well
-- as the distinct instance count.
def same := "@private same::fn(x:$T)->T{x}\n"
def forwardId := "@private pass::proc(x:$T)->T{return id(x)}\n" ++ privateId
#guard InstanceCases.evaluate same "same(42)" == Jobs.expected [42]
#guard InstanceCases.evaluate same "#runtime same(42)" == zero
#guard InstanceCases.evaluate same "#run same(42)" == Jobs.expected [42]
#guard InstanceCases.evaluate explicitT "#run f(int,42)" == Jobs.expected [42]
#guard InstanceCases.evaluate forwardId "#run pass(42)" == Jobs.expected [42]
#guard InstanceCases.evaluate purePair "#run apply(41,succ)" == Jobs.expected [42]
#guard InstanceCases.evaluate purePair "#run apply(41,succ)" "42" "vet" == Jobs.expected [42]
#guard InstanceCases.evaluate purePair "#run apply(43,pred)" "42" "run" == Jobs.expected [42]
#guard InstanceCases.evaluate purePair "#run apply(x=43,f=pred,R=int)" == Jobs.expected [42]
#guard InstanceCases.evaluate ("@private " ++ invoke ++ increment) "#run apply(41,inc)" == Jobs.expected [42]
#guard InstanceCases.evaluate pureForward "#run outer(41,inc)" == Jobs.expected [42]
#guard InstanceCases.evaluate recursive "#run again(42,2)" == Jobs.expected [42]
#guard run purePair "a:=#run apply(41,succ);b:=#run apply(41,pred);if a-b!=2{spin()}" ==
  Jobs.expected [42,40]

-- Same source site, same callback type, two selected callbacks.
-- Deduplication by the site alone would replace both results with 42.
def staged := "@private ask::proc($f:fn(int)->int)->int {return #run f(41)}\n" ++
  "up::fn(x:int)->int{x+1}\ndown::fn(x:int)->int{x-1}\n"
#guard tally staged "a:=ask(up);b:=ask(up)" == some 1
#guard tally staged "a:=ask(up);b:=ask(down)" == some 2
#guard InstanceCases.evaluate staged "ask(up)" == Jobs.expected [42]
#guard InstanceCases.evaluate staged "ask(down)" "40" == Jobs.expected [40]
#guard run staged "a:=ask(up);b:=ask(up);if a+b!=84{spin()}" == Jobs.expected [42]
#guard run staged "a:=ask(up);b:=ask(down);if a-b!=2{spin()}" == Jobs.expected [42,40]
#guard run staged "a:=ask(down);b:=ask(up);if b-a!=2{spin()}" == Jobs.expected [40,42]
#guard run staged "a:=ask(up);b:=ask(down);if a-b!=2{spin()}" "run" == Jobs.expected [42,40]
#guard run staged "a:=ask(up);b:=ask(down);if a-b!=2{spin()}" "vet" == Jobs.expected [42,40]
#guard run (staged.replace "#run f(41)" "#runtime f(41)") "a:=ask(up);b:=ask(down);if a-b!=2{spin()}" == zero

def top (defs expr : String) (use := "") :=
  Jobs.out (input (defs ++ "answer :: #run " ++ expr ++ "\n")
    ((if use.isEmpty then "" else use ++ ";") ++ "if answer!=42{spin()}"))
#guard top privateId "id(42)" "x:=id(3)" == Jobs.expected [42]
#guard top forwardId "pass(42)" "x:=pass(3)" == Jobs.expected [42]
#guard top purePair "apply(41,succ)" "x:=apply(3,pred)" == Jobs.expected [42]
#guard top staged "ask(up)" "x:=ask(up)" == Jobs.expected [42,42]
#guard top staged "ask(up)" "x:=ask(down);if x!=40{spin()}" == Jobs.expected [42,42,40]
#guard top staged "ask(up)" "x:=ask(down);y:=ask(up);if y-x!=2{spin()}" == Jobs.expected [42,42,40]

def ordered := "@private flip::proc(l:$T,r:T)->(T,T){return r,l}\n"
def duo := "two::proc()->(int,int){return 1,42}\n" ++ ordered
#guard run duo "a,b:=flip(two());if a!=42||b!=1{spin()}" == zero
#guard run duo "a,b:=flip(r=42,l=1);if a!=42||b!=1{spin()}" == zero
#guard tally duo "a,b:=flip(42,false)" == none
#guard tally duo "a,b:=flip(two(),3)" == none
#guard tally duo "a,b:=flip(l=two())" == none

-- Named scalar results are captured before deferred assignments.
def named := "@private answer::proc(x:$T)->(n:T){defer n=x;return}\n"
#guard InstanceCases.evaluate named "answer(42)" "0" == zero
#guard InstanceCases.evaluate named "answer(true)" "false" == zero
#guard InstanceCases.evaluate (named.replace "defer n=x" "n=x") "answer(42)" == zero
#guard tally (named.replace "n=x" "n=false") "x:=answer(42)" == none

def carry := "@private use::proc(data:[]$T)->T{return data[0]}\n"
#guard run carry "a:=[42,2];x:=use(a[:]);if x!=42{spin()}" == zero
#guard run carry "a:=[true,false];if !use(a[:]){spin()}" == zero
#guard run (carry.replace "return data[0]" "data[0]=data[1];return data[0]")
  "a:=[1,42];x:=use(a[:]);if x!=42||a[0]!=42{spin()}" == zero
#guard tally (carry.replace "return data[0]" "data[0]=data[1];return data[0]")
  "a:>[1,42];x:=use(a[:])" == none

-- A declaration policy applies to every generated body. A discarded
-- result or a runtime-false branch must not hide a source obligation.
def forbidden := "@(unused) bad::proc(x:int)->int{return x}\n" ++
  "@private f::proc(x:$T)->int{return bad(1)}\n"
#guard (Jobs.error (input forbidden "v:=f(42)")).any (·.rule == "attr-unused")
#guard (Jobs.error (input forbidden "if false {v:=f(42)}")).any (·.rule == "attr-unused")
#guard (Jobs.error (input (forbidden.replace "bad(1)" "42") "v:=f(42)")).isNone
def noAlloc := "@(private=\"file\",no_alloc) f::proc($T:typeid){when T==bool {a~:=make([]int,1)}}\n"
#guard run noAlloc "f(int)" == zero
#guard (Jobs.error (input noAlloc "f(bool)")).any (·.rule == "attr-no-alloc")
#guard (Jobs.error (input noAlloc "f(int);f(bool)")).any (·.rule == "attr-no-alloc")
#guard (Jobs.error (input noAlloc "if false {f(bool)}")).any (·.rule == "attr-no-alloc")
#guard run noAlloc "f(int);when false {f(bool)}" == zero

-- A host application checks the selected template. An unrelated
-- dormant header must be valid in its own right.
#guard top privateId "id(42)" == Jobs.expected [42]
#guard top forwardId "pass(42)" == Jobs.expected [42]
#guard top purePair "apply(41,succ)" == Jobs.expected [42]
#guard top staged "ask(up)" == Jobs.expected [42,42]
#guard top (privateId ++ explicitT) "id(42)" == Jobs.expected [42]
#guard (top (privateId ++ explicitT.replace "->T" "->Missing") "id(42)").isNone
#guard top idT "id(42)" == Jobs.expected [42]
#guard (Jobs.sample (input (purePair ++ "answer::#run apply(41,succ)\n")
  "if answer!=42{spin()}" "build" [] (ProbeCases.stub.replace "false" "true"))).isNone

-- Lexical labels and concrete dispatch stay distinct across forwarding.
def renamed := "@private caller::proc(x:$T,cb:proc(named:T)->T)->T{return cb(named=x)}\n" ++
  "up::proc(value:int)->int{return value+1}\n"
def nested := "@private relay::proc(x:$T,cb:$F)->T{return cb(named=x)}\n" ++
  renamed.replace "cb(named=x)" "relay(x,cb)"
#guard InstanceCases.evaluate renamed "caller(41,up)" == zero
#guard tally (renamed.replace "cb(named=x)" "cb(value=x)") "x:=caller(41,up)" == none
#guard InstanceCases.evaluate nested "caller(41,up)" == zero
#guard (InstanceCases.evaluate nested "#run caller(41,up)").isNone
#guard tally (nested.replace "cb(named=x)" "cb(value=x)") "x:=caller(41,up)" == none
#guard tally nested "x:=relay(41,up)" == none
#guard tally (nested.replace "cb(named=x)" "cb(x)") "x:=relay(41,up)" == some 1
#guard run (nested.replace "cb(named=x)" "cb(x)")
  "a:=relay(41,up);b:=caller(42,up);if a!=42||b!=43{spin()}" == zero

-- Private generic in a provider with a different local binding in main.
def otherFile (use provider : String) (action := "build") :=
  Jobs.out (Request.files ("import c \"calc\"\n" ++ Jobs.helpers ++
    "id::proc(x:int)->int{return 0}\nmain::proc(){if " ++ use ++ "!=42{spin()}}")
    action ("package calc\n" ++ provider))
def provider := privateId ++ "answer::proc(x:int)->int{return id(x)}\n"
#guard otherFile "c.answer(42)" provider == zero
#guard otherFile "#run c.answer(42)" provider == Jobs.expected [42]
#guard otherFile "c.answer(42)" provider "vet" == zero
#guard (otherFile "c.answer(42)" (provider.replace "id(x)" "id(true)")).isNone
#guard (otherFile "c.id(42)" provider).isNone

-- A callback read is mandatory even if the body never calls it.
def dropped := "@(unused) bad::proc(x:int)->int{return x}\n" ++
  "@private drop::proc(x:$T,f:$F)->T{return x}\n"
def atRead (before after : String) (cmd := "build") := do
  let c ← Jobs.error (input dropped (before ++ "bad" ++ after) cmd)
  let beginAt := ("package main\n" ++ ProbeCases.ti ++ Jobs.helpers ++
    dropped ++ "\nmain :: proc() {" ++ before).utf8ByteSize
  return c.rule == "attr-unused" && c.location == ("/p/main.thor",beginAt,beginAt+3)
#guard atRead "x:=drop(42," ")" == some true
#guard atRead "x:=drop(f=" ",x=42)" "run" == some true
#guard atRead "if false{x:=drop(42," ")}" "vet" == some true
#guard atRead "x:=#run drop(42," ")" == some true
#guard tally dropped "when false{x:=drop(42,bad)}" == some 0
#guard run dropped "when false{x:=drop(42,bad)};y:=drop(42,plus)" == zero
#guard run dropped "x:=drop(42,plus)" == zero
#guard (top dropped "drop(42,bad)").isNone
#guard (top dropped "drop(42,plus)").isNone
#guard top dropped "drop(42,twice)" == Jobs.expected [42]
end Production.Standard.General.Source.Raw.Tests.InstanceRunCases
