import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.ViewCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def test (s : String) (cmd := "build") := ok "" s cmd
def absentHere (s : String) := Optionals.gap "" s

-- Fresh headers share backing and preserve offsets. Array copies do not.
#guard test "a:=[1,2,3];v:=a[:];if len(v)!=3 || v[2]!=3 {spin()}"
#guard test "a:=[1,2,3];v:=a[1:];v[-1]=7;if a[2]!=7 || len(v)!=2 {spin()}" "run"
#guard test "a:=[1,2,3];v:[]int=a[:2];v[1]+=7;if a[1]!=9 {spin()}" "vet"
#guard test "a:=[1,2,3];v:=a[1:3];w:=v[:1];w[0]=8;if a[1]!=8 || v[0]!=8 {spin()}"
#guard test "a:=[1,2,3];v:=a[:];w:=v;v=a[2:];v[0]=8;if len(w)!=3 || w[2]!=8 {spin()}"
#guard test "a:=[1,2];b:=[3,4];v:=a[:];w:=v;v=b[:];v[0]=9;if w[0]!=1 || b[0]!=9 {spin()}"
#guard test "a:=[1,2];v:=a[:];a=[3,4];if v[1]!=4 {spin()}"
#guard test "a:=[1,2];v:=a[:];a[1],v[0]=v[0],a[1];if a[0]!=2 || v[1]!=1 {spin()}"
#guard test "a:=[1,2];v:=a[:];v[0],v[0]=8,9;if a[0]!=9 {spin()}"
#guard test "a:=[1,2];v:=a[:];v[0],v=v[1],v[1:];if a[0]!=2 || len(v)!=1 {spin()}"
#guard test "a:=[1,2];v:=a[:];v,v[0]=v[1:],9;if a[0]!=9 || v[0]!=2 {spin()}"
#guard test "a:=[1,2];v:>a[:];a[0]=9;if v[0]!=9 {spin()}"
#guard test "a:>[1,2];v:>a[1:];if len(v)!=1 || v[0]!=2 {spin()}"
#guard test "a:=[1,2];v:>a[:];w:>v[:];i:=w[0];i+=3;if i!=4 || v[0]!=1 {spin()}"
#guard test "a:=[1,2];v:>a[:];_=v;_=v[:]"
#guard test "a:[3]u8=[1,2,3];v:=a[1:];v[1]+=1;if a[2]!=4 {spin()}"
#guard test "a:[2][2]int;v:=a[:];v[0][1]=6;v[1]=[3,4];if a[0][1]!=6 || a[1][0]!=3 {spin()}"
#guard test "a:[2][2]int;v:=a[:];w:=v[1][:];w[1]=7;if a[1][1]!=7 {spin()}"
#guard test "a:[2][2]int;v:>a[:];w:=v[1];w[0]=4;if a[1][0]!=0 {spin()}"
#guard test "a:=[1,2];v:=a[1:1];if len(v)!=0 || 1 in v {spin()}"
#guard test "a:=[1,2,3];v:=a[1:];if 1 in v || 3 not_in v {spin()}"
#guard test "a:[0]int;v:=a[:];if len(v)!=0 {spin()}"
#guard test "a:=[1,2];v:[]int;v=a[:];if v[1]!=2 {spin()}"
#guard test "v:[]int;if len(v)!=0 {spin()}"
#guard Optionals.restricted "" "a:>[1,2];v:=a[:]"
#guard (Jobs.error (Optionals.sample "" "a:=[1,2];v:>a[:];v[0]=9")).map Cause.rule ==
    some "binding-immutable"
#guard Optionals.restricted "" "a:=[1,2];v:>a[:];w:=v"
#guard Optionals.restricted "" "a:=[1,2];v:>a[:];w:=v[1:]"
#guard (Jobs.error (Optionals.sample "" "a:=[1,2];v:>a[:];w:>v[:];w[0]=7")).map Cause.rule ==
    some "binding-immutable"
#guard Optionals.restricted "" "a:=[1,2];v:>a[:];w:=a[:];w=v"
#guard (Jobs.error (Optionals.sample "" "a:[2][2]int;v:>a[:];v[0][0]=5")).map Cause.rule ==
    some "binding-immutable"
#guard Optionals.restricted "" "a:[2][2]int;v:>a[:];w:=v[1][:]"
#guard absentHere "a:=[1,2];v:[]bool=a[:]"
#guard absentHere "a:=[1,2];v:=a[:];v[0]=false"
#guard absentHere "v:[]int;{a:=[1,2];v=a[:]}"
#guard absentHere "v:[]int;if true {a:=[1,2];v=a[1:]}"
#guard test "a:=[1,2];v:[]int;{v=a[:]};if v[1]!=2 {spin()}"

end Production.Standard.General.Source.Raw.Tests.ViewCases
