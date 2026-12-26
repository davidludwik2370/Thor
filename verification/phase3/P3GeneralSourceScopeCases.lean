import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.ScopeCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def test (s : String) (cmd := "build") := ok "" s cmd
def missing (s : String) := Optionals.gap "" s

#guard test "v ~:= make([]int,2);v[0]=7;if v[0]!=7 {spin()}"
#guard test "v~ := make([]int,2);v[-1]+=1" "run"
#guard test "v ~ := make([]int,2);v[1]=42" "vet"
#guard test "v~:>make([]int,1);if v[0]!=0 {spin()}"
#guard test "v ~:> make([]u8,3);if len(v)!=3 {spin()}" "run"
#guard test "v ~:> make([]int,0);if len(v)!=0 {spin()}" "vet"
#guard test "{v~:=make([]int,3);w:=v[1:];w[0]=9;if v[1]!=9 {spin()}}"
#guard test "v~:=make([]int,2);w:>v;v[0]=4;if w[0]!=4 {spin()}"
#guard test "v~:=make([]int,2);{v~:=make([]int,1);v[0]=4};if v[0]!=0 {spin()}"
#guard test "v~:=make([]int,2);defer v[0]=8;defer v[0]=5"
#guard test "v~:=make([]int,2);w~:=make([]int,3);defer copy(w,v)"
#guard test "a~,b~:=make([]int,1),make([]int,2);a[0]=4;b[1]=5"
#guard test "a~,b:=make([]int,1),7;if b!=7 {spin()}"
#guard test "_,a~,b~:=1,make([]int,1),make([]int,2);a[0]=4;b[1]=5"
#guard test "a~,b:=make([]int,1),make([]int,2);defer delete(b);b[0]=9"
#guard test "for i in 1..<4 {v~:=make([]int,i);if i==2 {continue};v[-1]=7}"
#guard test "for i in 1..<4 {v~:=make([]int,i);if i==2 {break};v[-1]=7}"
#guard test "v~:=make([]int,2);if len(v)==2 {return};spin()"
#guard test "if false {v~:=make([]int,3);spin()}"
#guard test "when false {bad~:=4}"
def give := "give::proc()->[]int{return make([]int,3)}"
def pair := "both::proc()->([]int,[]int){return make([]int,2),make([]int,3)}"
#guard ok give "v~:=give();if len(v)!=3 {spin()}"
#guard ok pair "x~,y~:=both();if len(x)!=2 || len(y)!=3 {spin()}"
#guard ok pair "x,y~:=both();defer delete(x);y[0]=3"
#guard ok pair "_,x~,y~,_:=3,both(),7;if len(y)!=3 {spin()}"
#guard ok "helper::proc()->int{v~:=make([]int,2);v[0]=42;return v[0]}" "if helper()!=42 {spin()}"
#guard missing "v~:=3"
#guard missing "v~:>true"
#guard missing "v~:[]int=make([]int,2)"
#guard missing "_~:=make([]int,1)"
#guard missing "if v~:=make([]int,1);len(v)>0 {}"
#guard (Jobs.error (Optionals.sample "" "v~:>make([]int,2);v[0]=1")).map Cause.rule ==
    some "binding-immutable"
#guard missing "v~:=make([]int,2);delete(v)"
#guard missing "v~:=make([]int,2);defer delete(v)"
#guard missing "v~:=make([]int,2);w:=v;delete(w)"
#guard missing "v~:=make([]int,2);w:=v[:];delete(w)"
#guard missing "v~:=make([]int,2);v=make([]int,3)"
#guard missing "a:=[1,2];v~:=a[:]"
#guard missing "a:=make([]int,2);v~:=a"
#guard missing "a~:=make([]int,2);v~:=a"
#guard missing "a~:=make([]int,2);v~:=a[1:]"
#guard missing "v~:=make([]int,2)[:]"
#guard missing "w:[]int;{a~:=make([]int,2);w=a[:]}"
#guard Optionals.gap "escape::proc()->[]int{x~:=make([]int,3);return x}" ""
#guard Optionals.gap "escape::proc()->[]int{x~:=make([]int,3);y:=x[1:];return y}" ""
#guard Optionals.gap "alias::proc(x:[]int)->[]int{return x[1:]}
escape::proc()->[]int{x~:=make([]int,3);return alias(x)}" ""
#guard Optionals.gap "give::proc(x:[]int)->[]int{return x}" "a:=[1,2];v~:=give(a[:])"
#guard Optionals.gap "drop::proc(x:[]int){delete(x)}" "a~:=make([]int,2);drop(a)"
#guard Optionals.gap "bad::proc()->(out:[]int){a~:=make([]int,3);out=a;return}" ""

end Production.Standard.General.Source.Raw.Tests.ScopeCases
