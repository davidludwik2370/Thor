import P3GeneralSourceDispatch
import P3GeneralSourceInstanceRunCases
import P3GeneralSourceImportCases
import P3GeneralSourceExitCases

namespace Production.Standard.General.Source.Raw.Tests.Reductions
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

def sum := "sum::proc(vals:[]$T)->T{total:T;for v in vals{total+=v};return total}"
def fixed := "sum::proc(vals:[]int)->int{total:int;for v in vals{total+=v};return total}"
def nums := "a:=[6,16,20];if sum(a[:])!=42{spin()}"
def fold := "fold::proc(vals:[]$T,acc:T,f:proc(x,y:T)->T)->T{total:=acc;for x in vals{total=f(total,x)};return total}"
def step := "step::proc(a,b:int)->int{return a*10+b}\n"
def combine := "a:=[1,2,3];if fold(a[:],0,step)!=123{spin()}"

def transform := "transform::proc(vals:[]$T,f:proc(x:T)->T)->[]T{r:=make([]T,len(vals));for v,i in vals{r[i]=f(v)};return r}"
def transBody := "a:=[3,21];v:=transform(a[:],mul);if v[1]!=42 || v[0]!=6 || a[1]!=21{spin()};delete(v)"
def mul := "mul::proc(v:int)->int{return v*2}\n"
def scale := "scale::proc(vals:[]$T,f:proc(x:T)->T){for v,i in vals{vals[i]=f(v)}}"
def inPlace := "a:=[3,21];scale(a[:],mul);if a[1]!=42 || a[0]!=6{spin()}"
def cb := "accept::proc(v:int)->bool{return v>2}\n"
def selectIf := "select_if::proc(vals:[]$T,f:proc(x:T)->bool)->[]T{n:=0;for v in vals{if f(v){n+=1}};r:=make([]T,n);j:=0;for v in vals{if f(v){r[j]=v;j+=1}};return r}"
def pickBody := "a:=[1,3,2,4];v:=select_if(a[:],accept);if len(v)!=2 || v[0]!=3 || v[1]!=4{spin()};delete(v)"
def less := "less::proc(a,b:int)->bool{return a<b}\n"
def sort2 := "order::proc(s:[]$T,lt:proc(a,b:T)->bool){if lt(s[1],s[0]){s[0],s[1]=s[1],s[0]}}"
def sortBody := "a:=[42,1];order(a[:],less);if a[0]!=1 || a[1]!=42{spin()}"
def apiOf (lib stmt : String) := (Request.api (Optionals.sample lib stmt)).map fun x =>
  x.signatures.filter fun t => t.2.1 == "template"

def constrained := sum.replace "->T{" "->T where T==int {"
def guarded := sum.replace "->T{" "->T where T in [int,uint] {"
def witness (x : Input) (limit : Nat := 2400) := do
  let z ← Jobs.sample x
  let .executable r := z.leaf | none
  let q ← Flow.enter r.project.machine (Flow.initial [] [])
  return (Flow.finish limit q == success,z.calls.length)

def tick := "tick::proc(x:[]int,n:int)->bool{x[0]=x[0]*10+n;return n!=1}"
def both := "both::proc(a,b:bool)->bool{if !a do return false;return b}"
def effects := "a:=[0];result:=both(tick(a[:],1),tick(a[:],2));if a[0]!=12 || result{spin()}"
def live := "edit::proc(data:[]int,x:int)->int{data[1]=11;return x}
reduce::proc(vals:[]$T,f:proc(data:[]T,x:T)->T)->T{total:T;for v in vals{total+=f(vals,v)};return total}"
def update := "a:=[2,3];v:=reduce(a[:],edit);if v!=13 || a[1]!=11{spin()}"
def folded := "dec::proc(a,b:int)->int{return a-b}
work::proc()->int{a:=[2,3];return fold(a[:],47,dec)}"

-- No lowering or action is associated with these procedure names.
-- Their own declarations, loops and callbacks supply the behavior.
def run (f action : String) (cmd := "run") := ok f action cmd
def unavailable (f action : String) := Optionals.gap f action
def basic := "import * \"thor:basic\""
def sumTokens := ["proc","(","vals",":","[","]","$","T",")","->","T"]
def alone : List Process.Signature := [("sum","template",sumTokens,[])]
#guard run sum nums
#guard apiOf sum nums == some alone
#guard apiOf fixed nums == some []
#guard apiOf ("@private "++sum) nums == some []
#guard apiOf (sum.replace "vals:" "vals /*ignored*/ : ") nums == some alone
#guard apiOf (sum.replace "total+=v" "total-=v") nums == some alone
#guard apiOf (sum.replace "vals:" "#ro vals:") nums ==
  some [("sum","template",["proc","(","#","ro","vals",":","[","]","$","T",")","->","T"],[])]
#guard apiOf constrained nums ==
  some [("sum","template",sumTokens,["where","T","==","int"])]
#guard apiOf guarded nums ==
  some [("sum","template",sumTokens,["where","T","in","[","int",",","uint","]"])]
#guard unavailable constrained "a:[2]u8=[1,2];v:=sum(a[:])"
def badSum := sum.replace "return total" "return false"
#guard (Jobs.error (Optionals.sample badSum nums)).any (fun e =>
  let start := ("package main\n" ++ Jobs.helpers ++ (badSum.splitOn "false").head!).utf8ByteSize
  e == ⟨"check","program-odin",("/p/main.thor",start,start+5),[]⟩)
#guard run sum ""
#guard apiOf sum "" == some alone
#guard unavailable (sum.replace "->T" "->Undefined") ""
#guard run sum "a:=[1,2,3];if sum(a[:0])!=0{spin()}"
#guard run sum "a:[2]u8=[255,2];if sum(a[:])!=1{spin()}"
def multi := "a:=[1,2,3];b:[2]u8=[20,22];if sum(a[:])!=6 || sum(b[:])!=42{spin()}"
#guard run sum multi
#guard apiOf sum multi == some alone
#guard apiOf sum (multi.replace "sum(a[:])!=6 || sum(b[:])!=42" "sum(b[:])!=42 || sum(a[:])!=6") == some alone
#guard run sum "a:=[1,2,3];b:=[42,3];z:=soa_zip(x=a[:],y=b[:]);if sum(z.x)!=3{spin()}"

-- Imports retain the defining signature and executable body.
def opened := ImportCases.inputAt "import c \"calc\"" (nums.replace "sum(" "c.sum(") "run"
  ("package numbers\n"++sum)
#guard Jobs.out opened == Jobs.expected []
#guard (Request.api opened).any fun api =>
  api.signatures.contains ("numbers.sum","template",sumTokens,[])
#guard ImportCases.installedWith sum basic nums "run" false
#guard ImportCases.installedWith sum "import _ \"thor:basic\" / sum" nums "build" false
#guard ImportCases.installedWith sum "import b \"thor:basic\"" (nums.replace "sum(" "b.sum(") "vet" false
#guard ImportCases.installedWith (sum.replace "total+=v" "total-=v") basic
  (nums.replace "!=42" "!=-42") "run" true
#guard ImportCases.installedWith (sum.replace "sum::" "accumulate::") basic
  (nums.replace "sum(" "accumulate(") "run" false

-- Values are evaluated in written order. A short-circuiting body
-- cannot suppress an argument. Visit each input at its current value.
#guard run (tick++"\n"++both) effects
#guard run (step++fold) combine
#guard run (step++fold) (combine.replace "fold(a[:],0,step)" "fold(f=step,vals=a[:],acc=0)")
#guard ImportCases.installedWith fold (basic++"\n"++step) combine "run" false
#guard run live update
#guard Optionals.restricted live (update.replace "a:=" "a:>")
#guard run (fold++"\n"++folded) "if work()!=42{spin()}"
#guard Jobs.out (Optionals.sample (fold++"\n"++folded) "if #run work()!=42{spin()}") == Jobs.expected [42]
#guard run (mul++transform) transBody
#guard run (mul++transform) (transBody.replace "a:=" "a:>")
#guard run (mul++scale) inPlace
#guard Optionals.restricted (mul++scale) (inPlace.replace "a:=" "a:>")
#guard run (cb++selectIf) (pickBody.replace "[1,3,2,4]" "[3,4]")
#guard witness (Optionals.sample (cb++selectIf) pickBody) == some (true,0)
#guard run (less++sort2) sortBody
#guard Optionals.restricted (less++sort2) (sortBody.replace "a:=" "a:>")
#guard unavailable (step++sort2) (sortBody.replace "less" "step")
#guard unavailable (cb++transform) (transBody.replace "mul" "accept")

end Production.Standard.General.Source.Raw.Tests.Reductions
