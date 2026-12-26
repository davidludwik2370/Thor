import P3GeneralSourceSpecializedGroupCases
import P3GeneralSourceInstanceCases

namespace Production.Standard.General.Source.Raw.Tests.ValueParameterCases
open PartC RequestTests Request ProbeRunCases
open GroupPortCases (expect)
open VariadicGroupCases (pair reversed rejected)
open DependentRequestCases (query)
open InstanceCases (tally compiled)
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 36000

def answers (ds call : String) (flag := true) :=
  DependentRequestCases.observed (query ds call) ==
    some (.native (if flag then "bool" else "int"))

-- A constant port disappears before runtime placement. It is still
-- read for signature formation, constraint evaluation and execution.
def one := "tag::proc($N:int)->int{return N}\n"
def idValue := "tag::proc($N:$T)->T{return N}\n"
def explicit := "tag::proc($T:typeid,$N:T)->T{return N}\n"
def test (ds call : String) (cmd := "run") :=
  succeeds ds ("if " ++ call ++ "!=42{spin()}") cmd

#guard test one "tag(42)"
#guard test one "tag(N=42)" "vet"
#guard test one "tag((40+2))" "build"
#guard test one "tag(int(42))"
#guard test ("k::42\n" ++ one) "tag(k)"
#guard succeeds one "k::42;if tag(k)!=42{spin()}"
#guard succeeds one "if tag(2)!=2||tag(3)!=3||tag(-2)!=-2{spin()}"
#guard answers one "tag(42)" false
#guard answers idValue "tag(true)"
#guard answers idValue "tag(42)" false
#guard test idValue "tag(42)"
#guard test explicit "tag(int,42)"
#guard succeeds explicit "if !tag(bool,true){spin()}"
#guard succeeds (one.replace "int" "bool") "if !tag(true)||tag(false){spin()}"
#guard test (one.replace "int" "u8") "tag(42)"
#guard test (one.replace "int" "f64") "tag(42.0)"
#guard succeeds (one.replace "int" "string") "if tag(\"abc\")!=\"abc\"{spin()}"
#guard answers "tag::proc($N:int)->bool{return N==42}" "tag(42)"
#guard test "tag::proc($N:int)->int{K::N+1;return K}" "tag(41)"
#guard test "tag::proc($N:int)->int{when N>1{return 42}else{return 7}}" "tag(2)"
#guard succeeds "tag::proc($N:int)->int{when N>1{return 42}else{return 7}}"
  "if tag(1)!=7||tag(2)!=42{spin()}"
#guard succeeds ("N::9\n" ++ one) "if N!=9||tag(42)!=42{spin()}"
#guard succeeds one "N:=9;if N!=9||tag(42)!=42{spin()}"
#guard succeeds one ""
#guard succeeds idValue ""
#guard test (one ++ "outer::proc($K:int)->int{return tag(K+1)}") "outer(41)"
#guard Jobs.out (input one "x:=#run tag(42);if x!=42{spin()}" "vet") == Jobs.expected [42]

-- Compare actual body counts as well as the observed result. Equal
-- spellings need not mean equal values and vice versa.
#guard tally one "x:=tag(1);y:=tag(2)" == some 2
#guard tally one "x:=tag(2);y:=tag(1+1);z:=tag(N=int(2))" == some 1
#guard tally one "x:=tag(-1);y:=tag(1)" == some 2
#guard tally idValue "x:=tag(true);y:=tag(1)" == some 2
#guard tally one "x:ti.result_type_of(tag(42))=0;y:=tag(42)" == some 1
#guard tally one "x:ti.result_type_of(tag(41))=0;y:=tag(42)" == some 2
#guard compiled (input one "x:ti.result_type_of(tag(42))=0") == some (1,[0],[])
#guard compiled (input one "x:=tag(42)") == some (1,[0],[[]])
#guard tally (one.replace "int" "string") "x:=tag(\"a\");y:=tag(\"b\")" == some 2
#guard tally (one.replace "int" "u8") "x:=tag(42);y:=tag(u8(42))" == some 1

def between := "f::proc(a:int,$N:int,b:int=1)->int{return a*N+b}"
def two := "f::proc($N:int,$K:int)->int{return 10*N+K}"
#guard test between "f(20,2,2)"
#guard test between "f(b=2,N=2,a=20)"
#guard test between "f(1,41)"
#guard compiled (input between "x:=f(b=2,N=2,a=20)") == some (1,[0],[[[1],[0]]])
#guard test two "f(4,2)"
#guard test two "f(K=2,N=4)"
#guard tally two "x:=f(4,2);y:=f(K=2,N=4)" == some 1
#guard tally two "x:=f(2,4);y:=f(K=2,N=4)" == some 2
#guard tally one "n:=42;x:=tag(n)" == none
#guard tally one "n:>42;x:=tag(n)" == none
#guard tally one "x:=tag(plus(41))" == none
#guard tally one "x:=tag(false)" == none
#guard tally one "x:=tag(42.5)" == none
#guard tally one "x:=tag(i32(42))" == none
#guard tally one "x:=tag()" == none
#guard tally one "x:=tag(int)" == none
#guard tally one "x:=tag(1,2)" == none
#guard tally one "x:=tag(n=42)" == none
#guard tally (one.replace "int" "u8") "x:=tag(256)" == none
#guard tally (one.replace "int" "u8") "x:=tag(-1)" == none
#guard tally explicit "x:=tag(bool,42)" == none
#guard tally explicit "x:=tag(int,true)" == none

def last := "f::proc($N:int,a:[N]int)->int{return a[N-1]}"
#guard test last "f(2,[2]int{3,42})"
#guard test last "f(a=[2]int{3,42},N=2)"
#guard succeeds last "a:=[2]int{1,42};if f(2,a)!=42{spin()}" "vet"
#guard answers last "f(2,[2]int{3,42})" false
#guard tally last "a:[3]int;x:=f(2,a)" == none
#guard tally last "a:[2]int;x:=f(3,a)" == none
#guard tally last "a:[2]int;x:=f(-1,a)" == none
#guard test "f::proc($N:int,a:[N+1]int)->int{return a[N]}" "f(1,[2]int{2,42})"
#guard test "f::proc($N:int)->int{a:[N]int;a[N-1]=42;return a[N-1]}" "f(2)"
#guard test "f::proc($N:int,x:[N]$T)->T{return x[N-1]}" "f(2,[2]int{2,42})"
#guard test "f::proc($N:int)->[N]int{return {1,42}}" "f(2)[1]"

def conditional := "f::proc($N:int)->int where N>1{return N}\n"
def literalGroup := pair "x:int" "$N:int"
def constrained := literalGroup.replace "{return true}" " where N>1{return true}"
def generic := pair "x:int" "$N:$T"
def fallback := "a::proc($N:int)->int{return 1}\nb::proc(x:int)->int{return 2}\npick::proc{a,b}\n"

#guard test conditional "f(42)"
#guard answers conditional "f(42)" false
#guard tally conditional "x:=f(1)" == none
#guard expect literalGroup "" "pick(42)" false
#guard expect (reversed literalGroup) "" "pick(42)" false
#guard expect literalGroup "" "pick(int(42))" false
#guard expect literalGroup "" "pick(40+2)" false "vet"
#guard expect literalGroup "n::42;" "pick(n)" false
#guard expect literalGroup "n:=42;" "pick(n)"
#guard expect literalGroup "n:>42;" "pick(n)"
#guard expect literalGroup "n:=42;" "pick(n+1)"
#guard expect (reversed literalGroup) "n:=42;" "pick(n)"
#guard expect literalGroup "" "pick(N=42)" false
#guard expect literalGroup "" "pick(x=42)"
#guard expect constrained "" "pick(1)"
#guard expect constrained "" "pick(2)" false
#guard expect (reversed constrained) "" "pick(1)"
#guard expect (reversed constrained) "" "pick(2)" false
#guard expect (pair "x:int" "$N:u8") "" "pick(42)"
#guard expect (pair "x:int" "$N:f64") "" "pick(42)"
#guard expect (pair "x:int" "$N:u8") "" "pick(u8(42))" false
#guard expect (pair "x:int" "$N:u8") "" "pick(300)"
#guard expect (pair "x:int" "$N:u8") "" "pick(-1)"
#guard expect generic "" "pick(42)" false
#guard expect generic "" "pick(true)" false
#guard expect generic "n:=42;" "pick(n)"
#guard expect (pair "x:bool" "$N:bool") "n:=42;" "pick(n==42)"
#guard expect (pair "x:bool" "$N:bool") "" "pick(true)" false
#guard expect (pair "x:bool" "$N:bool") "" "pick(1==1)" false
#guard rejected literalGroup "" "pick(true)"
#guard rejected (pair "x:bool" "$N:int") "n:=42;" "pick(n)" "vet"
#guard rejected (pair "x:bool" "$N:u8") "" "pick(256)"
#guard openCase (pair "x:int" "$N:Missing") "v:=pick(42)"
#guard openCase (literalGroup.replace "{return true}" " where missing(N){return true}") "v:=pick(42)"
#guard badAt (one.replace "$N:int" "$N:int=777") "" "777"
#guard badAt (one.replace "$N:int" "$N:int=777") "v:=tag(42)" "777"
#guard badAt "f::proc($N:int,x:int=N+1)->int{return x}" "v:=f(41)" "N+1"
#guard badAt "f::proc($N:int,x:int=N)->int{return x}" "v:=f(41,42)" "N"
#guard Jobs.out (input (one.replace "proc" "fn") "x:=tag(42);if x!=42{spin()}") == Jobs.expected [42]

-- Explicit type or constant arguments and folded operands are static.
-- If an inner operation may still stage, body selection has to wait.
-- Choosing the runtime fallback for the inner #run would produce 2.
#guard Jobs.out (input fallback "x:=pick(#run pick(42));if x!=1{spin()}") == Jobs.expected [1]
#guard Jobs.out (input fallback "x:=pick(1+(#run pick(42)));if x!=1{spin()}") == Jobs.expected [1]
#guard Jobs.out (input fallback "x:=pick(twice(21));if x!=1{spin()}") == Jobs.expected [42]
#guard Jobs.out (input fallback "x:=pick(plus(41));if x!=2{spin()}") == Jobs.expected []
#guard Jobs.out (input fallback "x:=pick(N=twice(21));if x!=1{spin()}") == Jobs.expected [42]
#guard Jobs.out (input one "x:=tag(#run tag(42));if x!=42{spin()}") == Jobs.expected [42]
#guard openCase one "x:=tag(missing(42))"
#guard openCase one "x:=tag(unbound)"
#guard openCase (one.replace "return N" "return missing(N)") "x:=tag(42)"
#guard openCase "tag::proc($N:int,x:int=int(N))->int{return x}" "v:=tag(42)"
#guard Jobs.out (input (one ++ "K::#run tag(42)\n") "x:=tag(K);if x!=42{spin()}") == Jobs.expected [42]
#guard Jobs.out (input (fallback ++ "K::#run pick(42)\n") "x:=pick(K);if x!=1{spin()}") == Jobs.expected [1]
#guard succeeds fallback "n:=42;if pick(n)!=2||pick(42)!=1{spin()}"
#guard succeeds fallback "n:=42;if pick(n+1)!=2{spin()}"
#guard succeeds one "x:=tag(42);if x!=42{spin()}" "vet"
#guard succeeds one "x:=tag(42);if x!=42{spin()}" "build"
#guard test "f::proc($N:int)->int{N:=42;return N}" "f(1)"
#guard test "f::proc($K:int,$N:int)->int{return K+N}" "f(N=2,K=40)"
def staticCall := "f::proc($N:int,$cb:fn(int)->int)->int{return cb(N)}"
#guard Jobs.out (input staticCall "if f(21,twice)!=42{spin()}" "run") == Jobs.expected [42]
#guard compiled (input staticCall "v:=f(21,twice)") == some (1,[1],[[]])
#guard tally staticCall "v:=f(21,twice);y:=f(22,twice)" == some 2
#guard tally staticCall "v:=f(21,twice);y:=f(cb=twice,N=21)" == some 1
#guard tally staticCall "n:=21;v:=f(n,twice)" == none
#guard tally staticCall "v:=f(21,plus)" == none
#guard test "f::proc($N:int,cb:proc(int)->int)->int{return cb(N)}" "f(21,twice)"
#guard test "f::proc($N:int,cb:proc(int)->int,$R:typeid=ti.result_type_of(cb(N)))->R{return cb(N)}"
  "f(21,twice)"
#guard test "f::proc($N:int,cb:proc(int)->int,$R:typeid=ti.result_type_of(cb(N)))->R{return cb(N)}"
  "f(21,twice,R=int)"
#guard tally "f::proc($N:int,cb:proc(int)->int,$R:typeid=ti.result_type_of(cb(N)))->R{return cb(N)}"
  "x:=f(21,twice,R=bool)" == none

-- Point to the supplied expression after named permutation, to the
-- predicate for a failed requirement, and to the default on a header.
#guard badAt one "runtime:=42;v:=tag(runtime)" "runtime"
#guard badAt one "runtime:>42;v:=tag(N=runtime)" "runtime" "program-odin" "vet"
#guard badAt one "runtime:=1;v:=tag(41+runtime)" "41+runtime" "program-odin" "run"
#guard badAt one "if tag(false)!=42{spin()}" "false"
#guard badAt one "v:=tag(42.5)" "42.5"
#guard badAt (one.replace "int" "u8") "v:=tag(256)" "256"
#guard badAt (one.replace "int" "u8") "v:=tag(-1)" "-1"
#guard badAt between "n:=40;v:=f(b=2,N=n,a=1)" "n"
#guard badAt two "n:=2;v:=f(K=n,N=4)" "n"
#guard badAt conditional "x:=f(1)" "N>1"
#guard badAt conditional "x:=f(0)" "N>1" "program-odin" "vet"
#guard badAt (conditional.replace "N>1" "N>0,N<42") "x:=f(42)" "N<42"
#guard badAt (conditional.replace "N>1" "N>1,missing(N)") "x:=f(1)" "N>1"
#guard openCase (conditional.replace "N>1" "missing(N),N>1") "x:=f(1)"
#guard badAt one "x:=true;y:=tag(x)" "x"
#guard badAt (one.replace "int" "bool") "n:=42;v:=tag(n==42)" "n==42"
#guard badAt (one.replace "$N:int" "$N:int=77") "" "77" "program-odin" "vet"
#guard badAt "f::proc($N:int,x:int=N+1)->int{return x}" "" "N+1"
#guard badAt "f::proc($N:int,x:int=N+1)->int{return x}" "v:=f(42,1)" "N+1"

-- Common scalar images are reference free. Check type, payload, and
-- canonical aliases separately from observations on the body graph.
def number (n : Int) : Constant := .literal (.whole n)
def atInt := ScalarInput.bind (.native "int")
#guard atInt (number 42) == some (Jobs.value 42)
#guard atInt (number 0) != atInt (number 1)
#guard atInt (number 1) != ScalarInput.bind (.native "u8") (number 1)
#guard atInt (number 1) != ScalarInput.bind (.native "bool") (.literal (.flag true))
#guard (atInt (number (2^63))).isNone
#guard (atInt (number (-(2^63)))).isSome
#guard (atInt (number (-(2^63)-1))).isNone
#guard (ScalarInput.bind (.native "string") (.text [])).isSome
#guard ScalarInput.bind (.native "string") (.text [97,0,98]) == some ⟨"string",[97,0,98],[]⟩
#guard (ScalarInput.read ⟨"string",[256],[]⟩).isNone
#guard (ScalarInput.read ⟨"bool",[2],[]⟩).isNone
#guard (ScalarInput.read ⟨"int",[42],[]⟩).isNone
#guard (ScalarInput.read ⟨"string",[],[(0,⟨8,1,0⟩)]⟩).isNone
#guard (ScalarInput.bind (.native "int") (.typed (.native "int") (.data (.flag true)))).isNone
#guard (ScalarInput.bind (.native "bool") (number 7)).isNone
#guard (ScalarInput.bind (.native "u8") (number 255)).isSome
#guard (ScalarInput.bind (.native "u8") (number 256)).isNone
#guard (ScalarInput.bind (.native "u8") (.typed (.native "int") (.data (.number 42)))).isNone


end Production.Standard.General.Source.Raw.Tests.ValueParameterCases
