import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.BufferCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def test (s : String) (cmd := "build") := ok "" s cmd
def unresolved (s : String) := Optionals.gap "" s

-- A complete result uses Jobs.out so an omitted cleanup, an invalid
-- access or a surviving frame slot all fail the positive check.
#guard test "v:=make([]int,3);v[1]=6;if v[0]!=0 || v[-2]!=6 || len(v)!=3 {spin()};delete(v)"
#guard test "v:=make([]int,0);if len(v)!=0 {spin()};delete(v)" "run"
#guard test "v:[]int;delete(v)" "vet"
#guard test "v:[]int=make([]int,4);defer delete(v);v[3]=7;if v[-1]!=7 {spin()}"
#guard test "v:>make([]int,2);defer delete(v);if v[0]!=0 {spin()}"
#guard test "n:u8=3;v:=make([]u8,n);defer delete(v);v[1]=255;if v[-2]!=255 {spin()}"
#guard test "v:=make([]bool,2);defer delete(v);v[1]=true;if !v[1] || v[0] {spin()}"
#guard test "v:=make([][2]int,3);defer delete(v);v[2][1]=7;if v[-1][1]!=7 {spin()}"
#guard test "v:=make([]int,2);w:=v;v[0]=1;if w[0]!=1 {spin()};delete(w)"
#guard test "v:=make([]int,2);defer delete(v);v[0]=4;w:>v[:];v[0]+=1;if w[0]!=5 {spin()}"
#guard test "v:=make([]int,2);defer delete(v);delete(v);v=make([]int,3);v[-1]=8"
#guard test "v:=make([]int,2);defer delete(v);w:=make([]int,3);defer delete(w);v,w=w,v;if len(w)!=2 {spin()}"
#guard test "a:=[1,2,3,4];n:=copy(a[1:],a[:]);if n!=3 || a[1]!=1 || a[2]!=2 || a[3]!=3 {spin()}"
#guard test "a:=[1,2,3,4];n:=copy(a[:],a[1:]);if n!=3 || a[0]!=2 || a[1]!=3 || a[2]!=4 {spin()}"
#guard test "a:=[1,2];b:=make([]int,3);defer delete(b);v:>a[:];copy(b,v);if b[1]!=2 || b[2]!=0 {spin()}"
#guard test "a:[2]u8=[3,4];b:=make([]u8,1);defer delete(b);if copy(b,a[:])!=1 || b[0]!=3 {spin()}"
#guard test "v:=make([]int,0);if copy(v,v)!=0 {spin()};delete(v)"
#guard test "v:=make([]int,3);defer delete(v);for &x,i in v {x=i};if v[-1]!=2 {spin()}"
#guard test "v:=make([]int,3);defer delete(v);defer v[0]=7"
#guard test "v:=make([]int,plus(2));if len(v)!=3 {spin()};delete(v)"
#guard ok "work::proc()->int{v:=make([]int,2);defer delete(v);v[0]=5;return v[0]}" "if work()!=5 {spin()}"
#guard ok "make::proc(x:int,y:int)->int{return x*y}" "if make(2,3)!=6 {spin()}"
#guard ok "delete::proc(v:[]int){v[0]=9}" "a:=[1,2];delete(a[:]);if a[0]!=9 {spin()}"
#guard ok "copy::proc(a:[]int,b:[]int)->int{return a[1]+b[0]}" "a:=[1,2];if copy(a[:],a[:])!=3 {spin()}"
#guard ok "give::proc()->[]int{return make([]int,3)}" "v:=give();defer delete(v);v[1]=6;if v[1]!=6 {spin()}"
#guard ok "take::proc(x:[]int){delete(x)}" "v:=make([]int,3);take(v)"
#guard ok "write::proc(v:[]int){v[0]+=1}" "v:=make([]int,2);defer delete(v);write(v);if v[0]!=1 {spin()}"
#guard Optionals.restricted "write::proc(v:[]int){v[0]+=1}" "v:>make([]int,2);defer delete(v);write(v)"
#guard unresolved "v:=make([]int,true)"
#guard unresolved "v:=make([2]int,3)"
#guard unresolved "v:=make([]int)"
#guard unresolved "v:=make([]int,1,2)"
#guard unresolved "v:[]bool=make([]int,1)"
#guard Optionals.restricted "" "a:=[1,2];v:>a[:];copy(v,a[:])"
#guard unresolved "a:=[1,2];b:=[true,false];copy(a[:],b[:])"
#guard unresolved "v:=1;delete(v)"
#guard unresolved "v:=make([]int,1);r:=delete(v)"
#guard unresolved "a:=[1,2];delete(a[:])"
#guard (Jobs.error (Optionals.sample "" "v:>make([]int,3);v[0]=1;delete(v)")).map Cause.rule ==
    some "binding-immutable"

-- A release right is a property of the complete header. Extent alone
-- cannot introduce it. Reject inconsistent or partial logical images.
def direct : Window := ⟨⟨7,1,0⟩,16,true,some 0⟩
def borrow : Window := {direct with owner := none}
def locked : Window := {borrow with mutable := false}
def copyHeader (w : Window) := (Slot.headerImage w).bind Slot.headerWindow
#guard copyHeader direct == some direct
#guard copyHeader borrow == some borrow
#guard copyHeader locked == some locked
#guard copyHeader {direct with owner := some 1} == none
#guard copyHeader {direct with base := ⟨7,1,1⟩} == none
#guard copyHeader {direct with size := 2^64} == none
#guard copyHeader {direct with mutable := false} == none
#guard ((Slot.headerImage direct).bind fun v => Slot.headerWindow {v with references := []}).isNone
#guard ((Slot.headerImage direct).bind fun v => Slot.headerWindow {v with bits := v.bits.take 15}).isNone
#guard ((Slot.headerImage direct).bind fun v => Slot.headerWindow {v with bits := v.bits.set 0 2}).isNone
#guard ((Slot.headerImage borrow).bind fun v => Slot.headerWindow {v with bits := v.bits.set 1 3}).isNone
#guard ((Slot.headerImage borrow).bind fun v => Slot.headerWindow {v with references := [(1,borrow.base)]}).isNone

end Production.Standard.General.Source.Raw.Tests.BufferCases
