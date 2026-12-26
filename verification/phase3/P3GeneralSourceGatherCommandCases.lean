import P3GeneralSourceCollectionCases
import P3GeneralSourceBodyCases

namespace Production.Standard.General.Source.Raw.Tests.GatherCommands
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 24000000

def first := "s:=[i*i for i in 1..<4];defer delete(s);if len(s)!=3 || s[2]!=9 {spin()}"
def filtered := "x:=[2,3,4];s~:=[v+i for v,i in x if v>2];if len(s)!=2 || s[0]!=4 || s[1]!=6 {spin()}"
def grow := "s~:=[dynamic]int{x for x in [1,1,2]};if len(s)!=3 || s[2]!=2 || cap(s)!=8 {spin()}"
#guard (requirements ("spin::proc(){spin()}\nf::proc(){" ++ first ++ "}")).isSome
#guard ok "" first
#guard ok "" filtered "run"
#guard ok "" grow "vet"

-- Each range bound runs once even if the producer changes storage
-- used by the upper bound. A false guard performs no output work.
def tick := "tick::proc(log:[]int,x:int)->int{log[0]=log[0]*10+x;return x}"
def filter := "keep::proc(log:[]int,x:int)->bool{log[0]=log[0]*10+x;return x!=2}"
def effects := "log:=[0];s~:=[tick(log[:],8) for i in tick(log[:],1)..<tick(log[:],4) if keep(log[:],i)];if len(s)!=2 || log[0]!=1418238 {spin()}"
#guard ok (tick ++ "\n" ++ filter) effects
#guard ok "" "s~:=[10/i for i in 0..<3 if i>0];if s[0]!=10 || s[1]!=5 {spin()}"
#guard ok "" "s~:=[1/i for i in 0..<1 if false];if len(s)!=0 {spin()}"
#guard ok "" "n:=0;s~:=[1/i for i in 0..<n];if len(s)!=0 {spin()}"
#guard ok "" "x:=[1,2,3];s~:=[x+1 for x in x if x!=2];if s[1]!=4 || x[1]!=2 {spin()}"
#guard ok "" "x:=3;s~:=[x for x in 0..=x];if s[3]!=3 || x!=3 {spin()}"
#guard ok "" "s~:=[x for x:int in -2..=1];if len(s)!=4 || s[0]!=-2 {spin()}"
#guard ok "" "s~:=[i for _,i in [7,9]];if s[1]!=1 {spin()}"
#guard ok "" "s~:=[7 for _ in 1..<2];if s[0]!=7 {spin()}"
#guard ok "" "s~:=[v for v,(i:i8) in [7,9] if i>0];if s[0]!=9 {spin()}"
#guard ok "" "x:=[7,9];a~:=[v for v in x[:]];b~:=[i for _,i in a];if b[1]!=1{spin()}"
#guard ok "" "x:=[7,9];s~:> []int{v for v in x};if s[1]!=9{spin()}"
#guard ok "" "s:[]int=[1 for x in 0..<2];s[0]=9;if s[0]!=9{spin()};delete(s)"
#guard ok "" "s~:=[dynamic]int{i for i in 0..<9};if cap(s)!=16 || s[8]!=8 {spin()}"
#guard ok "" "s~:=[dynamic]int{i for i in 0..<4 if false};if cap(s)!=0 {spin()}"
#guard ok "" "a~:=[dynamic]int{i for i in 0..<4};s~:=[x*x for x in a];if s[3]!=9{spin()}"
#guard ok "" "s~:=[..[i,i+1] for i in 1..=2];if len(s)!=4 || s[2]!=2 {spin()}"
#guard ok "" "a:=[4,6,7];s~:=[..a[:i] for i in 0..<3];if len(s)!=3 || s[2]!=6 {spin()}"
#guard ok "" "a~:=[dynamic]int{i for i in 0..<3};s~:=[..a for j in 0..<2];if len(s)!=6 || s[5]!=2{spin()}"
#guard ok single "s~:=[maybe(x==1) or_else 5 for x in 0..<2];if s[0]!=5 || s[1]!=42 {spin()}"
#guard ok "square::proc(x:int)->int{return x*x}" "s~:=[square(i) for i in 1..<3];if s[1]!=4{spin()}"
def edit := "edit::proc(a:[]int,v:int)->int{a[1]=8;return v}"
#guard ok edit "a:=[1,2];s~:=[edit(a[:],v) for v in a];if s[1]!=8 {spin()}"
#guard ok edit "a:=[1,2];s~:=[edit(a[:],v) for v in a[:]];if s[1]!=8 {spin()}"
#guard ok (edit ++ "\nsnap::proc(a:[2]int)->[2]int{return a}")
  "a:=[1,2];s~:=[edit(a[:],v) for v in snap(a)];if s[1]!=2 || a[1]!=8{spin()}"
def bump := "inc::proc(x:^int)->int{x^+=1;return x^}"
#guard ok bump "a:=[1,2];s~:=[inc(&v) for &v in a];if a[1]!=3 || s[0]!=2{spin()}"
#guard (Jobs.error (Optionals.sample "" "s~:>[i for i in 0..<2];s[0]=42")).map Cause.rule ==
    some "binding-immutable"
#guard Optionals.gap "" "s~:=[v for v in [1,2]];x:=v"
#guard Optionals.gap "" "s~:=[v for v,v in [1,2]]"
#guard Optionals.gap "" "s~:=[v for &v in [1,2]]"
#guard Optionals.gap "" "s~:=[v for v in [1,2] if v]"
#guard Optionals.gap "" "s~:=[v for v in [1,2] if missing()]"
#guard Optionals.gap "" "s~:=[..i for i in 0..<2]"
#guard Optionals.gap "" "s~:=[..true for i in 0..<2]"
#guard Optionals.gap "" "s~:=[i for i in 0..<2 if false];defer delete(s)"


-- Computed guards, signed quotient/remainder and a known bad divisor
-- follow the same operation as ordinary and compound arithmetic.
#guard ok "" "s~:=[x*x for x in 0..<10 if x%2==0];if len(s)!=5 || s[4]!=64{spin()}"
#guard ok "" "x:=-7;y:=3;if x/y != -2 || x%y != -1 {spin()};x/=y;if x != -2 {spin()}"
#guard ok "" "x:=-7;x%=3;if x != -1 {spin()}"
#guard ok "" "x:i8=12;y:i8=3;if x/y!=4 || x%y!=0 {spin()}"
#guard Optionals.gap "" "x:=1;x/=0"
#guard Optionals.gap "" "x:=1;x%=0"
#guard Optionals.gap "" "x:=1;s~:=[i/0 for i in 0..<x]"
#guard ok "" "a:=[1,2];s~:=[..a for _ in 1..<3];a[1]=9;if s[1]!=2 || s[3]!=2{spin()}"
#guard ok "" "n:=1;s~:=[x for x in 3..<n];if len(s)!=0 {spin()}"
#guard ok "" "s~:=[7 for x:u8 in 254..=255 if x==255];if len(s)!=1 || s[0]!=7 {spin()}"


#guard ok "" "s~:=[x for x in 0..<0];if len(s)!=0 {spin()}"
#guard ok "" "s~:=[1/x for x in 2..=0];if len(s)!=0 {spin()}"
#guard ok "" "s~:=[x for x in 2..<1];if len(s)!=0 {spin()}"
#guard ok "" "s~:=[x for x in 1..=1];if len(s)!=1 || s[0]!=1 {spin()}"


end Production.Standard.General.Source.Raw.Tests.GatherCommands
