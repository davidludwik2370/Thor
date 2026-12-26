import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.Arrays
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def body (s : String) (action := "build") := ok "" s action
def gapHere (s : String) := Optionals.gap "" s

-- Full source inputs. A wrong value enters spin, and success requires
-- the lexical owners to be gone. No staged calls unless listed.
#guard body "a:=[1,2,3];if a[1]!=2 || a[-1]!=3 || a[-3]!=1 {spin()}"
#guard body "a:=[?]int{7,8};if a[-1]!=8 {spin()}" "run"
#guard body "a:[3]int={};if a[0]!=0 || a[2]!=0 {spin()}" "vet"
#guard body "a:[0]int=[];if len(a)!=0 {spin()}"
#guard body "a:[2]u8=[1,255];if a[1]!=255 {spin()}"
#guard body "a:[2]bool={true,false};if !a[0] || a[1] {spin()}"
#guard body "a:[2]f64=[1,2];if a[1]!=2 {spin()}"
#guard body "a:[2][2]int;a[0][1]=7;a[1]=[8,9];if a[-2][-1]!=7 || a[-1][0]!=8 {spin()}"
#guard body "n::2;a:[n]int=[4,5];if len(a)!=n {spin()}"
#guard ok "Pair :: [2]int" "a:=Pair{7,8};b:Pair=a;if b[-1]!=8 {spin()}"
#guard gapHere "a:=[]"
#guard gapHere "a:=[1,true]"
#guard gapHere "a:[2]int=[]"
#guard gapHere "a:=[3]int{1,2}"
#guard gapHere "a:[1]int=[1,2]"
#guard gapHere "a:[1]u8=[256]"
#guard gapHere "a:[2]int=[2]int{1,2,3}"
#guard gapHere "a:[2]int=[2]u8{1,2}"
#guard gapHere "a:=[1,2];b:=a[true]"
#guard gapHere "a:=[1,2];b:=a[2]"
#guard gapHere "a:=[1,2];b:=a[-3]"

-- Value copies, captured destinations and location preservation.
#guard body "a:=[1,2];b:=a;b[0]=8;if a[0]!=1 || b[0]!=8 {spin()}"
#guard body "a:=[1,2];b:>a;a[1]+=40;if b[-1]!=2 || a[1]!=42 {spin()}"
#guard body "a:=[1,2];a[0],a[1]=a[1],a[0];if a[0]!=2 || a[1]!=1 {spin()}"
#guard body "a:=[1,2];i:=0;i,a[i]=1,9;if i!=1 || a[0]!=9 || a[1]!=2 {spin()}"
#guard body "a:=[1,2];a,a[0]=[3,4],5;if a[0]!=5 || a[1]!=4 {spin()}"
#guard body "a:=[1,2];a[0],a=5,[3,4];if a[0]!=3 || a[1]!=4 {spin()}"
#guard body "a:=[1,2];a[-1]*=3;a[0]+=a[1];if a[0]!=7 || a[1]!=6 {spin()}"
#guard body "a:=[1,2];i:u64=1;a[i]=5;if a[1]!=5 {spin()}"
#guard body "a:=[1,2];i:i8=-1;if a[i]!=2 {spin()}"
#guard body "a:=[1,2];a[1]=switch 1 {case 1:break;case:3};if a[1]!=2 {spin()}"
#guard (Jobs.error (Optionals.sample "" "a:>[1,2];a[-1]+=9")).map Cause.rule == some "binding-immutable"
#guard (Jobs.error (Optionals.sample "" "a:>[1,2];a[0]=7")).map Cause.rule == some "binding-immutable"
#guard gapHere "a:=[1,2];a[-1]=true"
#guard gapHere "a:=[1,2];a=[3,4,5]"

def pairMaker := "mk :: proc() -> [2]int {return [4,5]}"
#guard ok pairMaker "if mk()[-1]!=5 {spin()}"
#guard Optionals.gap pairMaker "mk()[0]=3"
#guard ok "pick :: proc(x:[2]int) -> int {return x[-1]}" "if pick([3,5])!=5 {spin()}" "vet"
#guard Optionals.gap "bad :: proc(x:[2]int) {x[0]=42}" "bad([4,5])"
#guard ok "makePair :: proc() -> (pair:[2]int) {pair[1]=5;return}" "if makePair()[1]!=5 {spin()}"
#guard ok "makePair :: proc() -> (pair:[2]int) {return [7,8]}" "if makePair()[0]!=7 {spin()}"
#guard ok "stall :: proc()->[2]int {spin(); return [1,2]}" "if len(stall())!=2 {spin()}"
#guard ok "len :: proc(a:[2]int)->int {return a[1]}" "if len([1,3])!=3 {spin()}"
#guard Jobs.out (Optionals.sample "" "a:=[#run plus(1),#run plus(2)];if a[1]!=3 {spin()}") == Jobs.expected [2,3]
#guard Jobs.out (Optionals.sample "" "a:=[8,9];a[#run plus(0)]=#run plus(3);if a[1]!=4 {spin()}") == Jobs.expected [1,4]

-- Membership evaluates the entire literal before searching.
#guard body "a:=[1,2];if 1 not_in a || 3 in a {spin()}"
#guard body "if 2 not_in [1,2] || 5 in [1,2] {spin()}"
#guard body "a:[0]int=[];if 2 in a || !(2 not_in a) {spin()}"
#guard body "a:[2]u8=[1,2];if 2 not_in a || 3 in a {spin()}"
#guard gapHere "a:=[1,2];b:=true in a"
#guard Jobs.out (Optionals.sample "" "if (#run plus(0)) not_in [#run plus(0),#run plus(2)] {spin()}") ==
  Jobs.expected [1,1,3]

end Production.Standard.General.Source.Raw.Tests.Arrays
