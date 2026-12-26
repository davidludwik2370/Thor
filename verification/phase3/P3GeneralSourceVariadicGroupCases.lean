import P3GeneralSourceGroupPortCases
import P3GeneralSourceDirectCases

namespace Production.Standard.General.Source.Raw.Tests.VariadicGroupCases
open PartC RequestTests Request ProbeRunCases
open GroupPortCases (expect)
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 36000

def pair (a b : String) :=
  "left::proc(" ++ a ++ ")->int{return 42}\n" ++
  "right::proc(" ++ b ++ ")->bool{return true}\n" ++
  "pick::proc{left,right}\n"

def fixed := pair "x:int" "xs:..int"
def reversed (s : String) := s.replace "left,right" "right,left"
def rejected (s setup invocation : String) (cmd := "build") :=
  let q := "ti.result_type_of(" ++ invocation ++ ")"
  badAt s (setup ++ "r:" ++ q) q "call-query" cmd

-- A slice by label is one ordinary argument, a spread costs one
-- variadic argument, and a missing rest has no supplied elements.
#guard expect fixed "" "pick(1)"
#guard expect fixed "" "pick()" false
#guard expect fixed "" "pick(1,2)" false "vet"
#guard expect fixed "x:[]int;" "pick(..x)" false
#guard expect (reversed fixed) "x:[]int;" "pick(xs=x)" false
#guard expect (reversed fixed) "" "pick(x=1)"
#guard rejected fixed "x:[]int;" "pick(x)"
#guard rejected fixed "x:[]int;" "pick(3,..x)"
#guard rejected fixed "x:[]int;" "pick(3,xs=x)" "vet"
#guard rejected fixed "x:[]int;" "pick(xs=x,xs=x)"
#guard rejected fixed "" "pick(true)" "run"
#guard openCase (pair "x:[]int" "x:..int") "x:[]int;r:ti.result_type_of(pick(x))"
#guard expect (pair "" "xs:..int") "" "pick()"

-- One dummy default costs less than the variadic penalty for
-- an untyped integer. Two tie. A typed value changes that penalty.
def one := pair "x:int,n:=1" "xs:..int"
def two := pair "x:int,n:=1,z:=2" "xs:..int"
#guard expect one "" "pick(1)"
#guard expect one "" "pick(1,2)"
#guard rejected two "" "pick(1)"
#guard rejected (reversed two) "" "pick(1)"
#guard expect two "" "pick(1,2)"
#guard rejected one "x:int;" "pick(x)"
#guard expect two "x:int;" "pick(x)" false
#guard expect (pair "x:i8" "xs:..int") "" "pick(1)" false
#guard expect (pair "x:i8" "xs:..int") "" "pick(i8(1))"
#guard expect (pair "x:int,n:i32" "x:int,xs:..int") "" "pick(1,1)" false

def alternatives := pair "xs:..int" "zs:..bool"
#guard rejected alternatives "" "pick()"
#guard expect alternatives "" "pick(1,2)"
#guard expect alternatives "" "pick(true,false)" false
#guard rejected alternatives "" "pick(true,1)"
#guard expect alternatives "x:[]int;" "pick(xs=x)"
#guard expect (pair "xs:..i8" "xs:..u8") "" "pick(1,128)" false
#guard rejected (pair "xs:..i8" "xs:..u8") "" "pick(1,127)"
#guard expect (pair "xs:..int" "xs:..bool,z:=1") "" "pick()"
#guard rejected (pair "x:int,xs:..int" "x:int,xs:..bool") "" "pick(1)"

-- The count is per delivered result, even when the same source
-- expression supplies both the fixed prefix and the first element.
def both := "give::proc()->(int,int){return 2,1}\n"
def split := both ++ pair "x:int,xs:..int" "xs:..int"
#guard expect split "" "pick(1)" false
#guard expect split "" "pick(1,2)"
#guard expect split "" "pick(give())"
#guard expect (reversed split) "x:[]int;" "pick(1,..x)"
#guard expect split "x:[]int;" "pick(1,xs=x)"
#guard expect (both ++ pair "x:int,y:int" "xs:..int") "" "pick(give())"
#guard rejected split "x:[]int;" "pick(1,2,..x)"

-- Check actual values, argument order and default placement as well
-- as the result type. An extra rest slot must not displace z.
def digits := "unused::proc(x:bool)->bool{return false}
digits::proc(x:int,r:..int,z:=1)->int {v:=x;for d in r{v=v*10+d};return v*z}
pick::proc{unused,digits}
"
#guard expect digits "" "pick(42)"
#guard expect digits "" "pick(4,2)"
#guard expect digits "" "pick(2,1,z=2)"
#guard expect digits "a:=[2];" "pick(4,..a[:])"
#guard expect digits "a:=[1];" "pick(2,..a[:],z=2)"
#guard expect digits "a:=[2];" "pick(z=1,r=a[:],x=4)"
#guard expect (digits ++ both) "" "pick(give(),z=2)"
#guard succeeds (digits ++ both)
  "v:ti.result_type_of(pick(3,give(),5,z=2))=pick(3,give(),5,z=2);if v!=6430{spin()}" "run"
#guard succeeds (digits ++ both) "if pick(give(),4,z=2)!=428{spin()}"
#guard succeeds (digits ++ "R::ti.result_type_of(pick(4,2))") "x:R=pick(4,2);if x!=42{spin()}" "vet"
#guard succeeds (digits ++ "inc::proc(x:^int)->int{x^+=1;return x^}")
  "n:=0;r:ti.result_type_of(pick(inc(&n),inc(&n)))=pick(inc(&n),inc(&n));if r!=12||n!=2{spin()}" "run"
#guard Jobs.out (input digits "v:=#run pick(4,2);if v!=42{spin()}" "vet") == Jobs.expected [42]

-- Charging the ordinary named slice the spread penalty would turn
-- a win into a tie and the true tie into a win for the other member.
def named := pair "r:..int" "r:[]int,k:=1"
#guard expect named "x:[]int;" "pick(r=x)"
#guard expect (reversed named) "x:[]int;" "pick(r=x)"
#guard rejected (pair "x:int,r:..int" "r:[]int,x:int") "x:[]int;" "pick(r=x,x=1)"

-- Two competing spreads have the same penalty, so also check
-- the slot classification before the winning member is selected.
def fees (args : String) (widths : List Nat) (spread : Bool) := do
  let s ← exampleOf ("f::proc(x:int,r:..int,z:=1){}\nmain::proc(){ f(" ++ args ++ ") }")
  let c ← Direct.atPath s ordinary "/p/s.thor" [1,1,1,0,0] widths
  return c.slots.map (List.countP (Types.Family.restAt c spread))
#guard fees "x=1,r=v,z=2" [1,1,1] false == some [0,0,0]
#guard fees "1,..v,z=2" [1,1,1] true == some [0,1,0]
#guard fees "vals(),2,z=3" [3,1,1] false == some [2,1,0]
#guard fees "1,z=2" [1,1] false == some [0,0]

end Production.Standard.General.Source.Raw.Tests.VariadicGroupCases
