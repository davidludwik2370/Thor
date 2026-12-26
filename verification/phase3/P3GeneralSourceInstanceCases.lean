import P3GeneralSourceDependentRequestCases

namespace Production.Standard.General.Source.Raw.Tests.InstanceCases
open PartC RequestTests Check
open ProbeRunCases (input)
open DependentCases (idT invoke scalarDep)
open DependentRequestCases (loaded)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 14000000

-- The exact same package supplies the uninstantiated template, type
-- arguments, body, entry and dependency graph. Type-only uses select
-- a body for checking but never enter the caller's execution graph.
def compiled (src : Input) := do
  let (s,cmd) ← loaded src
  let a := Question.answers (← Question.solve s)
  let ms : Check.Members s cmd ← Check.entries s a cmd
  guard (Check.closed ms)
  let rows := allRows ms
  let xs := ms.flatMap Member.more
  return (xs.length,xs.map (fun (x : Direct × Body.Routine s cmd) => x.2.calls.length),
    rows.flatMap fun (r : Body.Routine s cmd) => r.targets.filterMap fun (e : Direct) => e.selection.map fun _ => e.slots)

def tally (src action : String) :=
  (compiled (input src action)).map Prod.fst

def privateId := "@private " ++ idT

#guard tally idT "x:=id(42)" == some 1
#guard tally idT "x:=id(42);y:=id(3)" == some 1
#guard tally idT "x:=id(42);y:=id(true)" == some 2
#guard tally idT "x:=id(id(42))" == some 1
#guard tally idT "x:=id(id(42));y:=id(id(false))" == some 2
#guard tally idT "x:=id(42,43)" == none
#guard tally idT "x:bool=id(42)" == none
#guard tally idT "x:int=id(false)" == none
#guard tally idT "x:=id()" == none
#guard compiled (input idT "x:ti.result_type_of(id(42))=0") == some (1,[0],[])
#guard tally idT "x:ti.result_type_of(id(42))=0;y:=id(1)" == some 1
#guard tally idT "x:ti.result_type_of(id(42))=0;y:=id(false)" == some 2

def localT := "f::proc(x:$T)->T{y:T=x;return y}\n"
#guard tally localT "x:=f(42);y:=f(true)" == some 2
#guard tally (localT.replace "y:T" "y:int") "x:=f(true)" == none
#guard tally invoke "x:=apply(41,plus)" == some 1
#guard tally scalarDep "x:=pick(1,one)" == some 1
#guard tally scalarDep "x:=pick(1,one,R=bool)" == none

def run (decls code : String) (action := "build") :=
  Jobs.out (input decls code action)
def zero := Jobs.expected []
def evaluate (decls expr : String) (expected := "42") (action := "build") :=
  run decls ("v:=" ++ expr ++ ";if v!=" ++ expected ++ "{spin()}") action

#guard evaluate privateId "id(42)" == zero
#guard evaluate privateId "id(true)" "true" == zero
#guard evaluate privateId "id(id(42))" == zero
#guard evaluate ("@private " ++ localT) "f(42)" == zero
#guard evaluate ("@private " ++ invoke) "apply(41,plus)" == zero
#guard evaluate ("@private " ++ invoke) "apply(41,plus,R=int)" == zero

def explicitT := "@private f::proc($T:typeid,x:T)->T{return x}\n"
def betweenT := "@private f::proc(a:int,$T:typeid,x:T,b:int=0)->T{return x}\n"
def plumb := "@private f::proc(x:$T)->T{return id(x)}\n" ++ privateId
def selectT := "@private find::proc(x:$T)->int {
  when T == int { return x+1 } else {return 0}
}\n"
def recursive := "@private again::proc(x:$T,n:int)->T{
  if n==0{return x};return again(x,n-1)
}\n"

#guard compiled (input explicitT "x:=f(int,42)") == some (1,[0],[[[0]]])
#guard compiled (input explicitT "x:=f(x=42,T=int)") == none
#guard compiled (input explicitT "x:=f(T=int,x=42)") == none
#guard compiled (input explicitT "x:=f(int,x=42)") == some (1,[0],[[[0]]])
#guard compiled (input betweenT "x:=f(x=42,b=3,T=int,a=5)") == none
#guard compiled (input betweenT "x:=f(5,T=int,b=3,x=42)") == none
#guard compiled (input betweenT "x:=f(5,int,b=3,x=42)") == some (1,[0],[[[0],[2],[1]]])
#guard compiled (input betweenT "x:=f(5,int,42)") == some (1,[0],[[[0],[1]]])
#guard tally betweenT "x:=f(5,int,42);y:=f(8,int,x=6)" == some 1
#guard tally betweenT "x:=f(5,int,42);y:=f(8,bool,x=true)" == some 2
#guard tally explicitT "x:=f(bool,42)" == none
#guard tally explicitT "x:=f(int,false)" == none
#guard tally explicitT "x:=f(int,42,T=int)" == none
#guard tally explicitT "x:=f(3,42)" == none
#guard tally explicitT "x:=f(Unknown,42)" == none
#guard tally explicitT "x:=f(42)" == none
#guard evaluate explicitT "f(int,42)" == zero
#guard evaluate explicitT "f(int,x=42)" == zero
#guard evaluate betweenT "f(5,int,42)" == zero
#guard evaluate betweenT "f(5,int,b=3,x=42)" == zero
#guard evaluate betweenT "f(5,bool,true)" "true" == zero
#guard evaluate explicitT "f(ti.result_type_of(plus(0)),42)" == zero
#guard evaluate explicitT "f(bool,true)" "true" == zero
#guard tally plumb "x:=f(42);y:=f(false)" == some 4
#guard tally plumb "x:=f(42);y:=id(23)" == some 2
#guard evaluate plumb "f(42)" == zero
#guard evaluate plumb "f(false)" "false" == zero
#guard evaluate plumb "f(42)" "42" "run" == zero
#guard evaluate plumb "f(42)" "42" "vet" == zero
#guard evaluate recursive "again(42,3)" == zero
#guard tally recursive "x:=again(42,3);y:=again(true,2)" == some 2
#guard tally selectT "x:=find(41);y:=find(true)" == some 2
#guard evaluate selectT "find(41)" == zero
#guard evaluate selectT "find(true)" "0" == zero
#guard run selectT "if find(false)!=0||find(41)!=42{spin()}" == zero
#guard tally (selectT.replace "else {return 0}" "else {return true}") "x:=find(41)" == some 1
#guard tally (selectT.replace "else {return 0}" "else {return true}") "x:=find(false)" == none
#guard tally (selectT.replace "when T == int" "if true") "x:=find(false)" == none

def constraints := "@private f::proc(x:$T)->T where T in [int] {return x}\n"
#guard evaluate constraints "f(42)" == zero
#guard tally constraints "x:=f(false)" == none
#guard tally constraints "if false {x:=f(false)}" == none
#guard tally constraints "when false {x:=f(false)}" == some 0
#guard tally constraints "a:=f(42);x:=f(false)" == none
#guard tally (constraints.replace "[int]" "[int,bool]") "a:=f(42);x:=f(false)" == some 2
#guard tally (constraints.replace "[int]" "[unknown]") "x:=f(1)" == none
#guard tally (constraints.replace "return x" "return true") "x:=f(1)" == none
#guard tally (constraints.replace "return x" "return true") "x:ti.result_type_of(f(1))=0" == none

def forward := "@private " ++ invoke ++
  "@private outer::proc(x:$T,f:$F)->T{return apply(x,f)}\n"
def plusMinus := "@private " ++ invoke ++
  "succ::proc(x:int)->int{return x+1}\npred::proc(x:int)->int{return x-1}\n"
#guard compiled (input forward "x:=outer(41,plus)") == some (2,[1,1],[[[0],[1]],[[0],[1]]])
#guard evaluate forward "outer(41,plus)" == zero
#guard evaluate forward "outer(21,twice)" == Jobs.expected []
#guard evaluate (forward.replace "apply(x,f)" "apply(f=f,x=x)") "outer(41,plus)" == zero
#guard tally plusMinus "a:=apply(41,succ);b:=apply(43,pred)" == some 2
#guard tally plusMinus "a:=apply(41,succ);b:=apply(43,succ,R=int)" == some 1
#guard tally plusMinus "a:=apply(41,succ);b:=apply(f=succ,x=4)" == some 1
#guard tally plusMinus "a:=apply(41,succ);b:=apply(43,unknown)" == none
#guard run plusMinus "if apply(41,succ)!=42||apply(43,pred)!=42{spin()}" == zero
#guard run plusMinus "if apply(41,succ)==apply(41,pred){spin()}" == zero
#guard evaluate plusMinus "apply(f=pred,R=int,x=43)" == zero
#guard evaluate plusMinus "apply(R=int,x=41,f=succ)" == zero
#guard tally plusMinus "x:=apply(true,pred)" == none
#guard tally plusMinus "x:=apply(41,42)" == none
#guard tally plusMinus "x:=apply(41,pred,R=bool)" == none
#guard tally plusMinus "x:=apply(41,succ);y:=apply(41,pred,R=bool)" == none
#guard tally plusMinus "succ:=3;x:=apply(41,succ)" == none
#guard tally plusMinus "x:=apply(41,succ,R=int,R=int)" == none
#guard evaluate plusMinus "(apply(41,succ))" == zero
#guard evaluate ("@private " ++ invoke) "apply(41,plus)" "42" "vet" == zero
#guard tally (invoke.replace "return f(x)" "return f(true)") "x:=apply(41,plus)" == none
#guard tally (invoke.replace "return f(x)" "return x") "x:=apply(41,plus)" == some 1

-- Running out of derivation height never certifies a partial list.
def atDepth (defs block : String) (n : Nat) := do
  let (s,cmd) ← loaded (input defs block)
  let a := Question.answers (← Question.solve s)
  let ms ← Check.entriesAt s a cmd n
  return (ms.flatMap Check.Member.more).length

#guard atDepth plumb "x:=f(42)" 2 == none
#guard atDepth plumb "x:=f(42)" 3 == some 2
#guard atDepth plumb "x:=f(42)" 8 == some 2
#guard atDepth recursive "x:=again(42,3)" 2 == some 1
#guard atDepth plusMinus "x:=apply(41,succ)" 1 == none
#guard atDepth plusMinus "x:=apply(41,succ)" 2 == some 1
#guard atDepth plusMinus "x:=apply(41,succ);y:=apply(41,pred)" 2 == some 2

-- Reusing a label cannot collapse distinct callback choices.
def altered := do
  let (s,cmd) ← loaded (input plusMinus "x:=apply(41,succ);y:=apply(41,pred)")
  let a := Question.answers (← Question.solve s)
  let ms ← Check.entries s a cmd
  let [(x,_),(y,_)] := ms.flatMap Check.Member.more | none
  return (Body.agreesWith x x,Body.agreesWith x {y with head := x.head})
#guard altered == some (true,false)
end Production.Standard.General.Source.Raw.Tests.InstanceCases
