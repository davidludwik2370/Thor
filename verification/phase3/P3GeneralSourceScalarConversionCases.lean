import P3GeneralSourceGroupPortCases

namespace Production.Standard.General.Source.Raw.Tests.ScalarConversionCases
open PartC RequestTests Request ProbeRunCases
open GroupPortCases (expect)
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 36000

def competing := "narrow::proc(x:i8)->int{return 42}
many::proc(xs:..int)->bool{return true}
pick::proc{narrow,many}
"

-- The converted value has already acquired a type before comparison.
#guard expect competing "" "pick(1)" false
#guard expect competing "" "pick(i8(1))"
#guard expect competing "n:i8=1;" "pick(n)"
#guard expect competing "n:=128;" "pick(i8(n))"
#guard expect competing "Tiny::i8;" "pick(Tiny(1))"
#guard expect (competing ++ "Tiny::i8") "" "pick(Tiny(1))" true "vet"
#guard expect (competing ++ "small::i8(1)") "" "pick(small)"
#guard succeeds (competing ++ "R::ti.result_type_of(pick(i8(1)))")
  "v:R=pick(i8(1));if v!=42{spin()}"
#guard succeeds (competing ++ "inc::proc(p:^int)->int{p^+=1;return p^}")
  "n:=0;r:ti.result_type_of(pick(i8(inc(&n))))=pick(i8(inc(&n)));if r!=42||n!=1{spin()}" "run"
#guard expect (competing ++ "get::proc(n:int)->i8{return i8(n)}") "" "pick(get(1))"

-- Type syntax alone cannot designate a conversion. Check the binder.
#guard succeeds "i8::proc(n:int)->int{return n+1}" "if i8(41)!=42{spin()}"
#guard succeeds "" "i8::plus;if i8(41)!=42{spin()}"
#guard succeeds "" "x:[int(2)]int;if len(x)!=2{spin()}"
#guard succeeds "" "if int(i8(-1)) != -1{spin()}"
#guard succeeds "" "if int(u8(i8(1)))!=1{spin()}"
#guard succeeds "" "if int(true)!=1||i8(false)!=0{spin()}"
#guard succeeds "" "if i8(-128)!=-128||i8(127)!=127||u8(255)!=255{spin()}"
#guard succeeds "" "if f32(1.5)!=1.5||int(f64(2))!=2{spin()}"

-- A runtime value is converted at the operand site, including a
-- runtime parameter used during #run. Never truncate a source constant.
#guard succeeds "" "n:=128;if int(i8(n)) != -128{spin()}" "run"
#guard succeeds "" "n:=256;if u8(n)!=0{spin()}" "vet"
#guard succeeds "" "n:=-1;if u8(n)!=255{spin()}"
#guard succeeds "" "x:=3.75;if int(x)!=3{spin()}"
#guard succeeds "" "x:=-3.75;if i8(x)!=-3{spin()}"
#guard succeeds "" "x:=42;if f64(x)!=42.0{spin()}"
#guard succeeds "" "x:i8=42;if f32(x)!=42.0{spin()}"
#guard succeeds "" "x:=42.0;if f32(x)!=42.0{spin()}"
#guard succeeds "" "x:=42;if int(x)!=42{spin()}"
#guard succeeds "" "a:=-1;if !bool(a){spin()}"
#guard succeeds "" "a:u8=0;if bool(a){spin()}"
#guard succeeds "" "b:=true;if i8(b)!=1{spin()}"
#guard Jobs.out (input "wrap::fn(n:int)->int{int(u8(n))}"
  "v:=#run wrap(298);if v!=42{spin()}" "run") == Jobs.expected [42]

#guard badAt "" "x:=i8(128)" "128"
#guard badAt "" "x:=u8(-1)" "-1" "program-odin" "run"
#guard badAt "" "x:=i8(256/2)" "256/2"
#guard badAt "" "x:=int(3.5)" "3.5"
#guard badAt "" "x:=i8(f64(1.5))" "f64(1.5)"
#guard badAt "" "x:=i8(u8(128))" "u8(128)"
#guard badAt "" "x:=bool(1)" "1"
#guard badAt "N::i8(128)" "" "128"
#guard badAt "Tiny::i8" "n:=Tiny(128)" "128"
#guard badAt competing "r:ti.result_type_of(pick(i8(128)))" "128" "program-odin" "vet"
#guard badAt competing "r:ti.result_type_of(pick(i8(u8(128))))" "u8(128)"
#guard badAt "" "x:=i8(value=1)" "i8(value=1)"
#guard badAt "" "x:=i8()" "i8()"
#guard badAt "" "x:=i8(1,2)" "i8(1,2)"
#guard openCase "" "x:=i8(missing())"
#guard succeeds "" "when false{x:=i8(128)}"

end Production.Standard.General.Source.Raw.Tests.ScalarConversionCases
