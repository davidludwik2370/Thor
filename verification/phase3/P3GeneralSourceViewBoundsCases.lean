import P3GeneralSourceArrayBoundsCases

namespace Production.Standard.General.Source.Raw.Tests.ViewBoundsCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

open ArrayBounds
def test (s : String) := ok "" s "run"
def absentHere (s : String) := Optionals.gap "" s

#guard test "a:=[1,2,3];v:=a[-2:-1];if len(v)!=1 || v[0]!=2 {spin()}"
#guard test "a:=[1,2,3];v:=a[1:];w:=v[:-1];if len(w)!=1 || w[-1]!=2 {spin()}"
#guard test "a:=[1,2,3];v:=a[1:];w:=v[-2:2];if len(w)!=2 || w[-1]!=3 {spin()}"
#guard test "a:=[1,2,3];v:=a[1:];w:=v[2:];if len(w)!=0 {spin()}"
#guard test "a:=[1,2];v:=a[:];i:i8=-1;j:u8=2;if len(v[i:j])!=1 || v[i]!=2 {spin()}"
#guard test "a:=[1,2];v:[]int;w:=v[:];if len(w)!=0 {spin()}"
#guard absentHere "a:=[1,2];v:=a[:3]"
#guard absentHere "a:=[1,2];v:=a[-3:]"
#guard absentHere "a:=[1,2];v:=a[2:1]"
#guard absentHere "a:=[1,2];v:=a[true:]"
#guard absentHere "a:=[1,2];v:=a[:];w:=v[:false]"
#guard absentHere "a:=[1,2];v:=a[:];x:=v[false]"
#guard trapAt "a:=[1,2];i:=3" "a[:i]"
#guard trapAt "a:=[1,2];i:=-3" "a[i:]"
#guard trapAt "a:=[1,2];i:=2;j:=1" "a[i:j]"
#guard trapAt "a:=[1,2,3];v:=a[1:];i:=2" "v[i]"
#guard trapAt "a:=[1,2,3];v:=a[1:];i:=-3" "v[i]"
#guard trapAt "a:=[1,2,3];v:=a[1:];i:=-3" "v[i:]"
#guard trapAt "a:=[1,2,3];v:=a[:2];i:=3" "v[:i]"
#guard trapAt "a:=[1,2];v:=a[:];i:u128=18446744073709551616" "v[i]"
#guard trapAt "a:=[1,2];v:=a[:];i:i128=-18446744073709551616" "v[i:]"
#guard trapAt "v:[]int;i:=0" "v[i]"
#guard failsFirst "a:=[1,2];v:=a[:];i:=3;x:=v[" "v[i]" ":a[i]]"
#guard failsFirst "a:=[1,2];v:=a[:];i:=3;x:=" "v[i:]" "[a[i]]"
#guard failsFirst "a:=[1,2];v:=a[:];i:=3;" "v[i]" "=a[i]"
#guard failsFirst "a:=[1,2];v:=a[:];i:=3;if len(" "v[i:]" ")>0 {spin()}"
#guard crashed (dynamic "a:=[1,2];v:=a[:];i:=-3" "v[i]" ["-disable-assert"]) ==
  some (atIndex "a:=[1,2];v:=a[:];i:=-3" "v[i]")
#guard Jobs.out (dynamic "a:=[1,2];v:=a[:];i:=-2" "v[i]" ["-disable-assert","-no-bounds-check","-o:speed"]) ==
  Jobs.expected []

-- Observe both bound operands and the base. No duplicate evaluation
-- of a header expression for negative normalization or default high.
def events := "base::proc(a:[]int)->[]int{a[0]=a[0]*10+1;return a}
low::proc(a:[]int)->int{a[0]=a[0]*10+2;return 1}
high::proc(a:[]int)->int{a[0]=a[0]*10+3;return 3}"
#guard ok events "a:=[0,8,9];v:=base(a[:])[low(a[:]):high(a[:])];if a[0]!=123 || v[0]!=8 {spin()}"
#guard ok events "a:=[0,8,9];v:=base(a[:])[low(a[:]):];if a[0]!=12 || v[-1]!=9 {spin()}"
#guard ok events "a:=[0,8,9];v:=base(a[:])[:-1];if a[0]!=1 || len(v)!=2 {spin()}"
#guard ok events "a:=[0,8,9];base(a[:])[-1]+=1;if a[0]!=1 || a[2]!=10 {spin()}"
#guard ok events "a:=[0,8,9];if base(a[:])[low(a[:])]!=8 || a[0]!=12 {spin()}"

-- The bounds rule follows the defining file. Permissions travel
-- separately, with the selected formal at each import.
def mixed (marker : String) (args := "a[:]") (action := "run") : Input :=
  files ("import c \"calc\"\n" ++ Jobs.helpers ++
    "main::proc(){a:=[1,2];v:>a[:];i:=-1;c.set(" ++ args ++ ",i);if v[1]!=7 {spin()}}")
    action ("package calc" ++ marker ++ "\nset::proc(x:[]int,i:int){x[i]=7}\n") ""
def pos := ("package calc" ++ ArrayBounds.marker ++ "\nset::proc(x:[]int,i:int){").utf8ByteSize
#guard Jobs.out (mixed "") == Jobs.expected []
#guard Jobs.out (mixed "" "a[:]" "vet") == Jobs.expected []
#guard crashed (mixed ArrayBounds.marker) == some (("/p/calc/math.thor",pos,pos+4),"bounds")
def denied (action : String) :=
  let start := ("package main\nimport c \"calc\"\n" ++ Jobs.helpers ++ "main::proc(){a:=[1,2];").utf8ByteSize
  let use := start + "v:>a[:];i:=-1;c.set(".utf8ByteSize
  Jobs.error (mixed "" "v" action) == some ⟨"check","binding-slice",
    ("/p/main.thor",use,use+1),[("/p/main.thor",start,start+1)]⟩
#guard denied "run"
#guard denied "build"
#guard denied "vet"

def source := "pair::proc(x:[]int,b:bool)->([]int,bool){return x[1:],b}"
def two := "pair::proc(x:[]int,b:bool)->(int,[]int,bool){return 7,x,b}"
def statement := "a:=[1,2];v:>a[:];"
#guard ok source (statement ++ "w:>pair(v,false) or_else a[:];if w[0]!=1 {spin()}")
#guard ok source (statement ++ "w:=pair(a[:],true) or_else a[:];w[0]=9;if v[1]!=9 {spin()}")
#guard Optionals.restricted source (statement ++ "w:=pair(v,true) or_else a[:]")
#guard Optionals.restricted source (statement ++ "w:=pair(a[:],true) or_else v")
#guard ok two (statement ++ "k,_:=pair(v,false) or_else (1,_);k+=1;if k!=2 {spin()}")
#guard ok two (statement ++ "_,w:=pair(a[:],false) or_else (_,a[1:]);w[0]=9;if v[1]!=9 {spin()}")
#guard Optionals.restricted two (statement ++ "_,w:=pair(v,true) or_else (_,a[:])")
#guard Optionals.restricted two (statement ++ "_,w:=pair(a[:],true) or_else (_,v)")

end Production.Standard.General.Source.Raw.Tests.ViewBoundsCases
