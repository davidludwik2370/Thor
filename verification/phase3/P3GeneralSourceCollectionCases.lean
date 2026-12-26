import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.Collections
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def body (s : String) (action := "build") := ok "" s action
def gapHere (s : String) := Optionals.gap "" s

#guard body "a:=[1,2,3];s:=0;for v in a {s+=v};if s!=6 {spin()}"
#guard body "a:=[1,2];s:=0;for v,i in a {s+=v*i};if s!=2 {spin()}" "run"
#guard body "a:=[1,2];for &v in a {v+=1};if a[0]!=2 || a[1]!=3 {spin()}" "vet"
#guard body "a:=[1,2];s:=0;for _,i in a {s+=i};if s!=1 {spin()}"
#guard body "a:=[1,2];s:=0;for _,_ in a {s+=1};if s!=2 {spin()}"
#guard body "a:=[1,2];s:=0;for _,(i:u8) in a {s+=a[i]};if s!=3 {spin()}"
#guard body "a:[2]u8=[4,5];for &v,(i:u8) in a {v+=i};if a[1]!=6 {spin()}"
#guard body "a:[0]int;for _,(i:i8) in a {spin()}"
#guard body "a:[128]int;for _,(i:i8) in a {break}"
#guard gapHere "a:[129]int;for _,(i:i8) in a {break}"
#guard gapHere "a:=[1,2];for _,(i:bool) in a {break}"
#guard gapHere "a:=[1,2];for v,i,x in a {break}"
#guard gapHere "a:=[1,2];for i,i in a {break}"
#guard gapHere "a:=[1,2];for v in a {v+=1}"
#guard gapHere "a:=[1,2];for _,i in a {i+=1}"
#guard Optionals.restricted "" "a:>[1,2];for &v in a {v=7}" "binding-immutable"
#guard gapHere "for &v in [1,2] {v=7}"
#guard gapHere "a:=[1,2];for v in a {};v=5"
#guard body "a:=[1,2];v:=3;for v in a {if v>2 {spin()}};if v!=3 {spin()}"
#guard body "a:=[1,2];s:=0;for v,i in a {if i==0 {a[1]=7};s+=v};if s!=8 {spin()}"
#guard body "a:=[1,2];for &v,i in a {if i==0 {a=[7,8];v+=2}};if a[0]!=9 || a[1]!=8 {spin()}"
#guard body "a:=[1,2];for v,i in a {if i==0 {a[0]=7;if v!=1 {spin()}}}"
#guard body "a:=[1,2];for &v,i in a {defer {v+=1};if i==0 {continue};break};if a[0]!=2 || a[1]!=3 {spin()}"
#guard body "a:=[1,2];s:=0;for v,i in a {defer {a[1]=8};s+=v};if s!=9 {spin()}"
#guard body "s:=0;for v in [1,2,3] {s+=v};if s!=6 {spin()}"
#guard body "a:[2][2]int;for &v in a[0] {v=5};if a[0][1]!=5 || a[1][0]!=0 {spin()}"
#guard body "a:[2][2]int;for &v,i in a {v[i]=5};if a[0][0]!=5 || a[1][1]!=5 {spin()}"
#guard ok "f::proc(a:[2]int)->int {for x in a {return x};return 0}" "if f([7,8])!=7 {spin()}"
#guard Optionals.gap "f::proc(a:[2]int){for &x in a {x=7}}" "f([7,8])"
#guard Jobs.out (Optionals.sample "" "s:=0;for x in [#run plus(1),#run plus(2)] {s+=x};if s!=5 {spin()}") ==
  Jobs.expected [2,3]

end Production.Standard.General.Source.Raw.Tests.Collections
