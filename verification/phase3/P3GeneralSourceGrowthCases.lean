import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.GrowthCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def test (s : String) (cmd := "build") := ok "" s cmd
def absentHere (s : String) := Optionals.gap "" s
def empty := "a~:=make([dynamic]int);"
def space := "a~:=make([dynamic]int,2,4);"

-- Keep logical length independent from capacity and initialize a
-- zero header even in the absence of an allocation.
#guard test (empty ++ "if len(a)!=0 || cap(a)!=0 {spin()}")
#guard test "a:[dynamic]int;if len(a)!=0 || cap(a)!=0 {spin()};delete(a)"
#guard test "a:[dynamic]int;defer delete(a);append(&a,42);if a[0]!=42 {spin()}"
#guard test "a:=[1,2];v~:=make([dynamic]int,2);copy(v[:],a[:]);if v[-1]!=2 {spin()}"
#guard test (empty ++ "n:=append(&a,7);if n!=1 || len(a)!=1 || cap(a)!=8 || a[0]!=7 {spin()}") "run"
#guard test (space ++ "if len(a)!=2 || cap(a)!=4 || a[0]!=0 {spin()}") "vet"
#guard test (space ++ "a[-1]=5;append(&a,7,9);if len(a)!=4 || a[1]!=5 || a[-2]!=7 || a[-1]!=9 {spin()}")
#guard test (space ++ "append(&a,7,8,9);if len(a)!=5 || cap(a)!=16 || a[4]!=9 {spin()}")
#guard test (space ++ "reserve(&a,7);if len(a)!=2 || cap(a)!=7 {spin()}")
#guard test (space ++ "reserve(&a,3);if len(a)!=2 || cap(a)!=4 {spin()}")
#guard test (space ++ "a[1]=8;resize(&a,1);resize(&a,2);if a[1]!=0 || cap(a)!=4 {spin()}")
#guard test (space ++ "a[1]=8;resize(&a,1);resize(&a,6);if a[1]!=0 || a[5]!=0 || cap(a)!=6 {spin()}")
#guard test (space ++ "a[1]=8;clear(&a);if len(a)!=0 || cap(a)!=4 {spin()};append(&a,3);if a[0]!=3 {spin()}")
#guard test (space ++ "a[1]=8;n:=pop(&a);if len(a)!=1 || n!=8 || cap(a)!=4 {spin()}")
#guard test (empty ++ "n:=append(&a,1,2,3);if n!=3 || len(a)!=3 || a[1]!=2 {spin()}")
#guard test (space ++ "b:=[4,5];n:=append(&a,..b[:]);if n!=2 || len(a)!=4 || a[-1]!=5 {spin()}")
#guard test (space ++ "a[0]=4;a[1]=5;n:=append(&a,..a[:]);if n!=2 || a[2]!=4 || a[3]!=5 {spin()}")
#guard test "a~:=make([dynamic]int,1);b:=[3];append(&a,..b[:]);if cap(a)!=10 {spin()}"
#guard test "a~:=make([dynamic]int,1);append(&a,3);if cap(a)!=8 {spin()}"
#guard test (empty ++ "b:[]int;n:=append(&a,..b);if n!=0 || cap(a)!=0 {spin()}")
#guard test (space ++ "a[0]=7;b:=a[:];append(&a,9);if b[0]!=7 || len(b)!=2 || len(a)!=3 {spin()}")
#guard test (space ++ "a[0]=7;b:=a;append(&a,3);b[0]=9;if a[0]!=9 || len(b)!=2 {spin()}")
#guard test (space ++ "a[0]=7;b:=a[:];clear(&a);if b[0]!=7 || len(b)!=2 {spin()}")
#guard test (space ++ "a[0]=7;b:=a[:];clear(&a);resize(&a,1);if b[0]!=0 {spin()}")
#guard test (space ++ "a[0]=7;if 7 not_in a || 9 in a {spin()}")
#guard test (space ++ "for &v,i in a {v=i+3};if a[-1]!=4 {spin()}")
#guard test (space ++ "s:=0;for v in a {append(&a,7);s+=1};if s!=2 || len(a)!=4 {spin()}")
#guard test (space ++ "for v in a {append(&a,1,2,3);break};if len(a)!=5 {spin()}")
#guard test "a~:>make([dynamic]int,3);if len(a)!=3 || cap(a)!=3 || a[0]!=0 {spin()}"
#guard test "v:=make([dynamic]int,2);defer delete(v);append(&v,1,2);if v[-2]!=1 {spin()}"
#guard test "for i in 1..<4 {v~:=make([dynamic]int);append(&v,i);if i==2 {continue};append(&v,10)}"
#guard test "a~:=make([dynamic]int);b~:=make([dynamic]int,1);b[0]=7;append(&a,pop(&b));if a[0]!=7 || len(b)!=0 {spin()}"
#guard ok "sum::proc(a:[]int)->int{return a[0]+a[1]}" (space ++ "a[0]=7;if sum(a[:])!=7 {spin()}")
#guard ok "read::proc(a:[dynamic]int)->int{return a[-1]}" (space ++ "a[1]=9;if read(a)!=9 {spin()}")
#guard ok "create::proc()->[dynamic]int{return make([dynamic]int,1)}" "a~:=create();append(&a,8);if a[-1]!=8 {spin()}"
#guard ok "cap::proc(d:[dynamic]int)->int{return 42}" (space ++ "if cap(a)!=42 {spin()}")
#guard ok "append::proc(x:int)->int{return x+1}" "if append(5)!=6 {spin()}"
#guard ok "clear::proc(x:[]int){x[0]=8}" (space ++ "clear(a[:]);if a[0]!=8 {spin()}")

end Production.Standard.General.Source.Raw.Tests.GrowthCases
