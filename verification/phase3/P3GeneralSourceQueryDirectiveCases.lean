import P3GeneralSourceIndexedQueryCases

namespace Production.Standard.General.Source.Raw.Tests.QueryDirectiveCases
open PartC RequestTests ProbeRunCases
open ExaminedCases (ask)
open DependentRequestCases (mainCalls)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 40000000

def localType (call : String) := "x:" ++ ask call ++ "=42;if x!=42{spin()}"
def marked := "plus(#run bottom())"
def markedAlias := "R::" ++ ask marked ++ "\n"
def result (call : String) (decls := slow) (cmd := "build") (flags : List String := []) :=
  Jobs.out (input decls (localType call) cmd flags) == Jobs.expected []


-- No demand in a type, even when a marked operand would never return.
-- The same syntax in value position must still schedule a real job.
#guard result marked
#guard result marked slow "vet" Jobs.required
#guard result marked slow "run" Jobs.aggressive
#guard result "plus(#runtime bottom())"
#guard result "plus(#run plus(#run bottom()))"
#guard result "plus(#runtime #run bottom())"
#guard result "plus(#run plus(y=3,x=6))"
#guard succeeds "" "c::1;x:ti.result_type_of(plus(#run plus(c)))=1"
#guard badAt "" "c:>1;x:ti.result_type_of(plus(#run plus(c)))=1" "c" "phase-run"
#guard succeeds "" "h:=plus;x:ti.result_type_of(plus(#runtime h(40)))=1"
#guard openCase "" "h:=plus;x:ti.result_type_of(plus(#run h(40)))=1"
#guard result "plus(#run plus(x=1))"
#guard result "plus(#run plus(1)+1)"
#guard result "plus(#run twice(1))"
#guard result "id(#run bottom())" (slow ++ DependentCases.idT)
#guard result "apply(#run bottom(),plus)" (slow ++ DependentCases.invoke)
#guard result (IndexedQueryCases.selectH "#run index()" "#run plus(0)") IndexedQueryCases.scalar
#guard mainCalls (input slow ("x:" ++ ask marked ++ "=1")) == some 0
#guard succeeds slow ("R::" ++ ask marked ++ ";x:R=4;if x!=4{spin()}")
#guard succeeds (slow ++ markedAlias) "x:R=4;if x!=4{spin()}"
#guard Jobs.out (input slow ("x:" ++ ask marked ++ "=#run plus(41);if x!=42{spin()}") "run")
  == Jobs.expected [42]
#guard succeeds slow "n:=1;x:ti.result_type_of(plus(#runtime plus(n)))=2"
#guard badAt (slow.replace "return 3" "return true") (localType marked) "true"

-- The intrinsic requires the call itself. Marked operands retain their
-- own signature, phase and source location.
#guard badAt "" (localType "#run plus(1)") (ask "#run plus(1)") "call-query"
#guard badAt "" (localType "(#runtime plus(1))") (ask "(#runtime plus(1))") "call-query"
#guard badAt "" (localType "int(1)") (ask "int(1)") "call-query"
#guard badAt "" (localType "plus(#run plus(false))") "false"
#guard badAt "" (localType "plus(#runtime false)") "#runtime false"
#guard badAt "" (localType "plus(#run int(1))") "#run int(1)" "phase-run"
#guard badAt "" (localType "plus(#run spin())") "#run spin()" "phase-run"
#guard badAt ProbeCases.pair (localType "plus(#run pair(1))") "#run pair(1)" "phase-run"
#guard badAt "" (localType "plus(#run plus(#runtime 1))") "#runtime 1" "phase-run"
#guard badAt slow (localType "plus(#run plus(#runtime bottom()))") "#runtime bottom()" "phase-run"
#guard badAt "" (localType "plus(#run 5)") "#run 5" "phase-run"
#guard badAt "" (localType "plus(#run (plus(1)))") "#run (plus(1))" "phase-run"
#guard badAt "" (localType "plus(#run #runtime plus(1))") "#run #runtime plus(1)" "phase-run"
#guard badAt "" "n:=1;x:ti.result_type_of(plus(#run plus(n)))=2" "n" "phase-run"
#guard badAt "" "n:=1;x:ti.result_type_of(plus(#run plus(x=n)))=2" "n" "phase-run"
#guard openCase "" (localType "plus(#run unknown(1))")
#guard badAt "" (localType "..plus(1)") (ask "..plus(1)") "call-query"

-- Carry more than a single type through local storage. Reading both
-- fields distinguishes packing in source order from layout order.
def row := ask "pair(4)"
def named := "x:" ++ row ++ "={valid=true,total=42};if x.total!=42||!x.valid{spin()}"
def plain := "x:" ++ row ++ "={42,true};if x.total!=42||!x.valid{spin()}"
def both := ProbeCases.pair ++ "R::" ++ row ++ "\n"
#guard succeeds ProbeCases.pair ("x:" ++ row ++ ";if x.total!=0||x.valid{spin()}")
#guard succeeds ProbeCases.pair named "run"
#guard succeeds ProbeCases.pair plain "build"
#guard succeeds ProbeCases.pair plain "vet"
#guard succeeds both "x:=R{valid=true,total=42};if x.total!=42||!x.valid{spin()}"
#guard succeeds both "x:R={};x.total=42;x.valid=true;if x.total!=42||!x.valid{spin()}"
#guard succeeds ProbeCases.pair ("R::" ++ row ++ ";x:R={42,true};if x.total!=42{spin()}")
#guard succeeds (ProbeCases.pair.replace "return x,true" "spin();return x,true") named
#guard succeeds "pair::proc(x:int)->(int,bool){return x,true}"
  ("x:" ++ row ++ "={v1=true,v0=3};if !x.v1||x.v0!=3{spin()}")
#guard openCase both "x:R={true,42}"
#guard openCase both "x:R={missing=1}"
#guard openCase both "x:R={total=1,total=2}"
#guard openCase both "x:R={1}"
#guard openCase both "x:R=[1,2]"
#guard openCase both "x:R={42,true};x.missing=1"
#guard openCase both "x:R={42,true};x.valid=1"
#guard openCase both "x:R={42,true};x.total=false"

-- The working store and signatures use the same structural identity.
-- Never let a fresh anonymous layout circumvent a binding restriction.
def protectedField (op : String) := Id.run do
  let block := "x:>R{42,true};x.total" ++ op ++ "7"
  let some e := Jobs.error (input both block) | return false
  let start := ("package main\n" ++ ProbeCases.ti ++ Jobs.helpers ++ both ++ "\nmain :: proc() {").utf8ByteSize
  let pos := start + "x:>R{42,true};".utf8ByteSize
  return e == ⟨"check","binding-immutable",("/p/main.thor",pos,pos+7),[("/p/main.thor",start,start+1)]⟩

#guard protectedField "="
#guard protectedField "+="
#guard succeeds both "x:R={};x=R{41,false};x={44,true};if x.total!=44{spin()}"
#guard succeeds both "x:R={42,true};y:=x;y.total=1;if x.total!=42{spin()}"
#guard succeeds both "x:R=R{1,true};y:ti.result_type_of(pair(99))=x;if y.total!=1{spin()}"
#guard succeeds both "x:R=R{1,true};z:=&x;z.total=3;if x.total!=3{spin()}"
#guard openCase (both ++ "other::proc()->(t:int,v:bool){return 42,true}\nS::ti.result_type_of(other())\n")
  "x:R=R{1,true};y:S=x"
#guard succeeds (both ++ "test::proc(a:R)->int{return a.total}\n")
  "x:R={1,true};if test(x)!=1{spin()}"
#guard succeeds (both ++ "f::proc()->R{return {42,true}}\n") "if f().total!=42{spin()}"
#guard succeeds (both ++ "other::proc()->(a:R,b:int){return R{1,true},2}\nT::ti.result_type_of(other())\n")
  "x:T={a=R{1,true},b=2};if x.a.total!=1{spin()}"
#guard succeeds (both ++ "T::struct{a:R,b:int}\n")
  "x:T={a=R{1,true},b=2};if x.a.total!=1{spin()}"

-- The declared callback interface supplies the visible labels. Its
-- table entry and the two recursive calls are checked, never invoked.
def fromTable := "x:" ++ ask IndexedQueryCases.call ++ "={b=true,a=42};if x.a!=42||!x.b{spin()}"
#guard succeeds IndexedQueryCases.table fromTable "build"
#guard succeeds IndexedQueryCases.table fromTable "run"
#guard succeeds IndexedQueryCases.table fromTable "vet"
#guard openCase IndexedQueryCases.table (fromTable.replace "a=42" "z=42")
#guard openCase IndexedQueryCases.table (fromTable.replace "x.a" "x.z")
#guard openCase IndexedQueryCases.table (fromTable.replace "x.b" "x.done")

-- Reflection must not truncate result lists to match the runtime slot.
def reflected (decls aliasName expected : String) :=
  (Request.api (input decls "")).any (fun x => x.reflection.contains (aliasName,expected))

#guard reflected IndexedQueryCases.table "F" "proc(n:int)->(a:int,b:bool)"
#guard reflected IndexedQueryCases.table "G" "proc(k:int)->(flag:int,done:bool)"
#guard reflected (IndexedQueryCases.table ++ "Callbacks::[2]F\n") "Callbacks"
  "[2]proc(n:int)->(a:int,b:bool)"
#guard reflected "Test::fn(x:int)->(int,bool,int)" "Test" "fn(x:int)->(int,bool,int)"
#guard reflected "Test::proc(#ro x:[]int)->(int,bool)" "Test" "proc(#ro x:[]int)->(int,bool)"
#guard reflected "Test::proc(#mut x:[]int)->(int,bool)" "Test" "proc(#mut x:[]int)->(int,bool)"
#guard reflected "Test::proc(x:int)" "Test" "proc(x:int)"
#guard reflected both "R" "struct{total:int,valid:bool}"
#guard succeeds (IndexedQueryCases.table ++ "Callbacks::[1]F\n") (fromTable.replace "[1]F" "Callbacks")
#guard openCase IndexedQueryCases.table "callbacks:=[1]F{values};a,b:=callbacks[0](1)"
#guard badAt IndexedQueryCases.table (fromTable.replace "](get())" "](false)") "false"
#guard badAt IndexedQueryCases.table (fromTable.replace "[get()]" "[false]") "false"
#guard succeeds IndexedQueryCases.table (fromTable.replace "get()" "#run get()")

end Production.Standard.General.Source.Raw.Tests.QueryDirectiveCases
