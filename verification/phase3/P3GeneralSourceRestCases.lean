import P3GeneralSourceServiceCases
import P3GeneralSourceDirectCases
import P3GeneralSourceProbeRunCases

namespace Production.Standard.General.Source.Raw.Tests.RestCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

-- The declared parameter list determines the boundary, independent of
-- the operands or the order in which names are supplied.
def shape (sig : String) :=
  (headerOf ("f::proc(" ++ sig ++ "){}")).map fun h =>
    h.inputs.map fun x => (x.param.type,x.param.variadic)
def ints := Ground.native "int"
#guard shape "x:int,r:..int" == some [(ints,false),(.slice ints,true)]
#guard shape "r:[]int" == some [(.slice ints,false)]
#guard shape "r:..int,z:=1" == some [(.slice ints,true),(ints,false)]
#guard (shape "a,b:..int").isNone
#guard (shape "r:..int,z:bool").isNone
#guard (shape "r:..int,s:..bool").isNone
#guard (headerOf "f::proc()->(r:..int){}").isNone

def place (args : String) (ns : List Nat) := do
  let s ← exampleOf ("f::proc(x:int,r:..int,z:=1){}\nmain::proc(){ f(" ++ args ++ ") }")
  let c ← Direct.atPath s ordinary "/p/s.thor" [1,1,1,0,0] ns
  return (c.slots,c.omitted.map Prod.fst,c.arity,c.bundle.map Rest.Bundle.count)
#guard place "1" [1] == some ([[0]],[1,2],3,none)
#guard place "1,2" [1,1] == some ([[0],[1]],[2],3,some 1)
#guard place "pair(),8,z=3" [2,1,1] == some ([[0,1],[3],[2]],[],4,some 2)
#guard place "1,pack(),z=3" [1,3,1] == some ([[0],[1,3,4],[2]],[],5,some 3)
#guard place "1,..r,z=4" [1,1,1] == some ([[0],[1],[2]],[],3,none)
#guard place "z=3,r=s,x=1" [1,1,1] == some ([[2],[1],[0]],[],3,none)
#guard (place "1,2,r=s" [1,1,1]).isNone
#guard (place "1,2,..s" [1,1,1]).isNone
#guard (place "..x,s" [1,1]).isNone
#guard (place "1,..pair()" [1,2]).isNone
#guard (place "x=1,..s" [1,1]).isNone
#guard (place "1,s,z=3,z=4" [1,1,1,1]).isNone
#guard (place "1,r=pair()" [1,2]).isNone
#guard (place "z=1" [1]).isNone

def decimal := "digits::proc(x:int,r:..int,z:=1)->int {v:=x;for d in r{v=v*10+d};return v*z}"
def val (args : String) (expected := "42") :=
  "if digits(" ++ args ++ ")!=" ++ expected ++ "{spin()}"
def give := "give::proc()->(int,int){return 1,2}\n"
#guard ok decimal (val "42")
#guard ok decimal (val "4,2") "vet"
#guard ok decimal (val "2,1,z=2") "run"
#guard ok (give ++ decimal) (val "give(),3,z=2" "246")
#guard ok (give ++ decimal) (val "4,give()" "412")
#guard ok decimal ("a:=[2,3];" ++ val "4,..a[:1]")
#guard ok decimal ("a:=[1];" ++ val "z=2,r=a[:],x=2")
#guard Optionals.gap decimal "a:=[1];v:=digits(4,a[:])"
#guard Optionals.gap decimal "v:=digits(4,2,false)"
#guard Optionals.gap decimal "v:=digits(4,r=2)"
#guard Optionals.gap decimal "v:=digits(4,..2)"
#guard Jobs.out (Optionals.sample decimal "v:=#run digits(4,2);if v!=42{spin()}") == Jobs.expected [42]

-- Evaluation is eager even when the reduction stops at the first
-- false. A later argument can mutate a previously supplied view.
def allB := "and::proc(values:..bool)->bool{for value in values {if !value do return false};return true}"
def anyB := "or::proc(values:..bool)->bool{for value in values {if value do return true};return false}"
def flags := "a:=[true,false];if and(..a[:]) || !or(values=a[:]) {spin()}"
def reduce := allB ++ "\n" ++ anyB
#guard ok reduce "if !and() || or() || !and(true,true) || or(false,false){spin()}"
#guard ok reduce flags "run"
#guard ImportCases.installedWith reduce "import * \"thor:basic\"" flags "vet" false
#guard ok (allB ++ "\n" ++ Reductions.tick) (Reductions.effects.replace "both(" "and(")
def late := "set::proc(v:[]bool)->bool{v[0]=true;return true}
first::proc(v:..bool,ok:=false)->bool{return v[0] && ok}"
#guard ok late "a:=[false];if !first(..a[:],ok=set(a[:])){spin()}"

-- A spread borrows its caller's storage. Element packs copy the
-- values and retire their private backing after the return.
def put := "put::proc(v:..int){v[0]=42}"
def borrow := "borrow::proc(v:..int)->[]int{return v[:]}"
def indirect := borrow ++ "\nrelay::proc(x:..int)->[]int{return borrow(..x)}"
#guard ok put "a:=[0];put(a[0]);if a[0]!=0{spin()}"
#guard ok put "a:=[0];put(..a[:]);if a[0]!=42{spin()}"
#guard ok put "a:=[0];put(v=a[:]);if a[0]!=42{spin()}"
#guard Optionals.restricted put "a:=[0];x:>a[:];put(..x)"
#guard Optionals.gap "drop::proc(v:..int){delete(v)}" "drop(1)"
#guard Optionals.gap borrow "x:=borrow(42)"
#guard Optionals.gap indirect "x:=relay(42)"
#guard ok indirect "a:=[1];b:=relay(..a[:]);b[0]=42;if a[0]!=42{spin()}"

-- The marker cannot migrate from the receiver to the argument.
#guard Optionals.gap "" "a:=[1];n:=len(..a)"
#guard Optionals.gap "" "a:=[1];n:=len(..a[:])"
#guard Optionals.gap "" "a~:=make([dynamic]int);v:=[1];append(..&a,v[:])"
#guard ok "" "a~:=make([dynamic]int);v:=[42];append(&a,..v[:]);if a[0]!=42{spin()}"

def generic := "first::proc(v:..$T)->T{return v[0]}"
def typed := "head::proc($T:typeid,v:..T)->T{return v[0]}"
#guard ok generic "if first(42,2)!=42 || !first(true,false){spin()}"
#guard ok generic "a:=[42];if first(..a[:])!=42{spin()}"
#guard ok generic "a:=[42];if first(v=a[:])!=42{spin()}"
#guard ok typed "if head(int,42,2)!=42{spin()}"
#guard Optionals.gap generic "a:=first(1,false)"
#guard Optionals.gap generic "a:=first()"
#guard Optionals.gap generic "a:=[1];b:=first(1,a[:])"
#guard Jobs.out (Optionals.sample generic "v:=#run first(42,3);if v!=42{spin()}" "vet") == Jobs.expected [42]
def invoke := "apply::proc(f:$F)->int{return f(4,2)}"
#guard ok (decimal ++ "\n" ++ invoke) "if apply(digits)!=42{spin()}"
def sliceFunc := "front::proc(v:[]int)->int{return v[0]}"
def restFunc := "front::proc(v:..int)->int{return v[0]}"
def takesSlice := "\ntake::proc(x:$T,f:proc(v:[]T)->T)->T{a:=[x];return f(a[:])}"
def takesRest := "\ntake::proc(x:$T,f:proc(v:..T)->T)->T{return f(x,43)}"
def testCall := "if take(42,front)!=42{spin()}"
#guard ok (sliceFunc ++ takesSlice) testCall
#guard ok (restFunc ++ takesRest) testCall
#guard Optionals.gap (sliceFunc ++ takesRest) testCall
#guard Optionals.gap (restFunc ++ takesSlice) testCall
#guard ok "live::proc(v:..int){defer {if v[1]!=42{spin()}}}" "live(1,42)"
#guard ok "live::proc(v:..int){defer v[0]=42}" "a:=[0];live(..a[:]);if a[0]!=42{spin()}"
#guard Optionals.gap generic "x:=first(..42)"
#guard ok (give ++ typed) "if head(int,give())!=1{spin()}"
def ask := "R::ti.result_type_of(digits(4,2))"
#guard ProbeRunCases.succeeds (decimal ++ "\n" ++ ask) "x:R=42;if x!=42{spin()}"
#guard ProbeRunCases.openCase (decimal ++ "\n" ++ ask.replace "4,2" "4,true") ""

end Production.Standard.General.Source.Raw.Tests.RestCases
