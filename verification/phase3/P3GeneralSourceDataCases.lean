import P3GeneralSourceDataWitness
import P3GeneralSourceImportCases

namespace Production.Standard.General.Source.Raw.Tests.InitialData
open PartC Startup Sequence.Fold Resolved.Core
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

def image (source : String) := (exampleOf source).bind Data.build
def total (xs : Option Data.Table) :=
  xs.bind fun rows => rows.mapM fun v => (Constant.typed v.type v.value).integer?
def ints (src : String) := total (image src)
def blocked (src : String) := (exampleOf src).isSome && (image src).isNone

#guard ints "v:=1" == some [1]
#guard ints "v:int" == some [0]
#guard ints "v:int=1" == some [1]
#guard ints "v:>1" == some [1]
#guard ints "v,w:int" == some [0,0]
#guard ints "v,w:int=1,2" == some [1,2]
#guard ints "v,w:=w,1" == some [1,1]
#guard ints "v,w:=1,v" == some [1,1]
#guard ints "v:=w+1\nw:=1" == some [1,2]
#guard ints "v:=w+1\nw:>c*2\nc::20" == some [40,41]
#guard ints "v:=w+x\nw:=x+1\nx:=1" == some [1,2,3]
#guard ints "when false {v:=v+1}\nv:=1" == some [1]
#guard ints "when false {v:=missing()}" == some []
#guard ints "when true {v:int=5} else {v:=0}\nthen:=v*2" == some [5,10]
#guard ints "v:=#switch 2 {case 1:missing;case 2:42;case:0}" == some [42]
#guard ints "v:=y when true else missing\ny:=7" == some [7,7]
#guard ints "I::int\nv:I=42" == some [42]
#guard ints "v:=42\nmain::proc(){v=0}" == some [42]
#guard blocked "v:=v"
#guard blocked "x:=y\ny:=x"
#guard blocked "x:=2\ny:=x\nz:=z+y"
#guard blocked "x:bool=2"
#guard blocked "x:int=true"
#guard blocked "flag:=true\nv:=1 when flag else 2"
#guard blocked "flag:>true\nwhen flag {v:=1}"
#guard blocked "v:=one()\none::proc()->int{return 1}"
#guard blocked "v:=#run one()\none::fn()->int{1}"
#guard (image "v~:=1").isNone
#guard ints "v, _ :=1,2" == some [1]
#guard blocked "v, _ :int=1,true"
#guard blocked "v,w:=1"
#guard blocked "v:=1\nv:=2"

def multi (lib : String) := Tests.indexOf [
  ⟨"/p","main.thor",ThorFrontResolve.spelling
    "package main\nimport \"calc\" / counter\nv:=counter+calc.counter\n"⟩,
  ⟨"/p/calc","math.thor",ThorFrontResolve.spelling lib⟩]
#guard total ((multi ImportCases.live).bind Data.build) == some [1,2]
#guard ((multi "package numbers\n@private counter:=1\n").bind Data.build).isNone

open RequestTests Request
def execute (x : Input) : Option Flow.Answer := do
  let p ← Data.trial host x 4
  let q ← Flow.enter p.machine (Flow.initial [] [])
  Flow.finish 2000 q

def check (extra body : String) (cmd := "run") :=
  execute (files (extra ++ "\nspin::proc(){spin()}\nmain::proc(){" ++ body ++ "}") cmd) == success

#guard check "v:=1" "if v!=1{spin()}"
#guard check "v:=1" "v+=2;if v!=3{spin()}"
#guard check "v:=1\ninc::proc(){v+=1}" "inc();inc();if v!=3{spin()}"
#guard check "v:int" "if v!=0{spin()};v=9;if v!=9{spin()}"
#guard check "v:>1" "if v!=1{spin()}"
#guard check "v,w:=w+1,2" "if v!=3||w!=2{spin()}"
#guard check "v:=1\n@(init) setup::proc \"contextless\"(){v+=1}" "if v!=2{spin()}"
#guard check "v:bool" "if v{spin()};v=true;if !v{spin()}"
#guard check "v:[3]int" "v[2]=42;if v[0]!=0||v[2]!=42{spin()}"
#guard check "v:string" "v=\"word\""
#guard check "v:=1" "v:=2;if v!=2{spin()}"
#guard check "v:=1\nget::proc()->int{return v}" "v:=2;if get()!=1{spin()}"


-- Empty initial values are different from unresolved declarations.
def kind (src : String) :=
  (image src).map (List.map fun x => (x.mutable,Constant.typed x.type x.value |>.flag?))
#guard kind "live:bool\nready:>true" == some [(true,some false),(false,some true)]
#guard ints "v:=1\nx:=#switch 1 {case 1:v;case:0}" == some [1,1]
#guard blocked "v:=1\nx:=#switch v {case 1:2;case:0}"
#guard blocked "v:>1\nN::v+1\nw:=N"
#guard blocked "v:=1\nN::v\nw:=N"
#guard blocked "v:=3\nx:[v]int"
#guard check "v:=1\nget::proc(v:int)->int{return v+1}" "if get(8)!=9||v!=1{spin()}"
#guard check "v:=1\nget::proc()->int{return v}" "if get()!=1{spin()};v=9;if get()!=9{spin()}" "vet"
#guard check "x:=0\nrecurse::proc(n:int){if n>0{x+=1;recurse(n-1)}}" "recurse(3);if x!=3{spin()}" "build"
#guard check "a,b:int=20,22" "a,b=b,a;if a!=22||b!=20{spin()}"
#guard check "c:>1\nx:=c+1" "c:=3;c+=1;if x!=2||c!=4{spin()}"
#guard check "v:=1\nu:=v+1" "v=9;if u!=2{spin()}"
#guard check "v:=1\nwhen false {v:=missing()}" "if v!=1{spin()}"
#guard check "v:=1" "defer {v+=1};if v!=1{spin()}"
#guard check "v:=[3]int{1,2,3}" "if v[2]!=3{spin()}"
#guard check "v:[3]int={1,2,3}" "if v[2]!=3{spin()}"
#guard check "v:> [1,2,3]" "if v[2]!=3{spin()}"
#guard check "v:= [2][2]int{{1,2},{3,4}}" "if v[1][0]!=3{spin()}"
#guard check "v:=[2]int{}" "if v[1]!=0{spin()}"
#guard check "v:= [2]int{n,n+1}\nn:=2" "n+=1;if v[0]!=2||v[1]!=3{spin()}"
#guard check "v:=[2]int{1,2}\nw:=v" "v[0]=9;if w[0]!=1{spin()}"
#guard blocked "v:=[2]int{1}"
#guard blocked "v:=[2]int{1,true}"
#guard blocked "v:[3]int=[2]int{1,2}"

def missing (s : String) := (Data.trial host (files s) 4).isNone
#guard missing "v:>1\nmain::proc(){v=2}"
#guard missing "v:>1\nmain::proc(){v+=2}"
#guard missing "v:>1\nmain::proc(){p:=&v;_ = p}"
#guard missing "v:>1\nget::fn()->int{v}\nmain::proc(){}"
#guard missing "v:=1\nget::fn()->int{v}\nmain::proc(){}"
#guard missing "v:=1\nwhen v==1 {x:=2}\nmain::proc(){}"
#guard missing "v:=1\nx::v\nmain::proc(){}"
#guard missing "v:=1\n#assert(v==1)\nmain::proc(){}"
#guard missing "v:=1\nmain::proc(){v=true}"
#guard missing "v:bool\nmain::proc(){v=1}"
#guard missing "v:=2\n@(init) bad::proc \"contextless\"(n:int){v=n}\nmain::proc(){}"
#guard check "v:=counter()\ncounter::proc \"contextless\"()->int{return 1}" "if v!=1{spin()}"

-- All variables are established before the first hook. A given counter
-- has one cell even under two different file-scope spellings. The main
-- defer precedes fini. Calling the same program again starts fresh.
def provider := "package numbers
counter:int=1
@(init) enter::proc \"contextless\"(){counter=2}
inc::proc(){counter+=1}
"
def user := "import \"calc\" / counter
copy:=counter+calc.counter
spin::proc \"contextless\"(){spin()}
@(init) enter::proc \"contextless\"(){counter+=5}
@(fini) leave::proc \"contextless\"(){if counter!=10{spin()}}
main::proc(){
  if copy!=2||counter!=7||calc.counter!=7{spin()}
  calc.inc()
  if counter!=8{spin()}
  calc.counter+=1
  if counter!=9{spin()}
  defer {counter+=1}
}"
#guard execute (files user "run" provider) == success
#guard execute (files user "build" provider) == success
#guard execute (files user "vet" provider) == success
-- Keep a changed oracle from passing because the reader lacked a rule.
def exceeds (test : String) :=
  let x := files test "run" provider
  (Data.trial host x 4).isSome && (execute x).isNone
#guard exceeds (user.replace "counter!=10" "counter!=11")
#guard exceeds (user.replace "copy!=2" "copy!=4")
#guard exceeds (user.replace "counter!=8" "counter!=7")
#guard (Data.trial host (files user "run" (provider.replace "counter:int=1" "counter:>1")) 4).isNone
#guard (Data.trial host (files user "run" (provider.replace "counter:int=1" "@private counter:int=1")) 4).isNone


#guard missing "v:>[1,2]\nmain::proc(){v[0]=3}"
#guard missing "v:=1\nbad::proc(){v=true}\nmain::proc(){}"
#guard check "v:=1\nwhen false {bad::proc(){v=true}}" "if v!=1{spin()}"
#guard check "v:[3]int\nw:=2" "v[w]=7;if v[2]!=7{spin()}"
#guard check "v:>[1,2,3]" "if v[-1]!=3{spin()}"
#guard check "v:=[1,2,3]\nt:=v" "v[1]=9;if t[1]!=2{spin()}"
#guard check "v:=1\nbump::proc(){defer {v+=1};v+=1}" "bump();if v!=3{spin()}"
#guard check "v:=1\n@(init) setup::proc \"contextless\"(){v+=1}" "if v!=2{spin()}" "build"

def failedIndex := do
  let x := files "v:=[1,2,3]\nw:=3\nmain::proc(){v[w]=4}" "run"
  let .trapped pos _ := (← execute x).result | none
  return pos
#guard failedIndex.isSome
#guard ((Data.trial host (files user "run" provider) 0)).isNone
#guard ((Data.trial host (files user "run" provider) 4)).isSome


end Production.Standard.General.Source.Raw.Tests.InitialData
