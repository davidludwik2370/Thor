import P3GeneralSourceDependentCases
import P3GeneralSourceProbeRunCases

namespace Production.Standard.General.Source.Raw.Tests.DependentRequestCases
open PartC RequestTests
open ProbeCases (ti pair number)
open DependentCases (idT simpleDep invoke work invokeJob answer typed scalarDep)
open ProbeRunCases (input edges)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 14000000

-- Stop at the source boundary under review. A checked query is not
-- itself a checked executable, even when used to type main's locals.
def loaded (x : Input) := do
  let w := Physical.effective x
  let i ← ThorShipReads.run w (Origins.prepare host (Origins.request x))
  let j := Requests.key (Reviewed.canonical i)
  let img ← config host j
  let q := Discovery.after w (follow host j img) j.root 4
  let s ← Replies.index host j (← finish img q) w
  return (s,j.command)

def observed (x : Input) (name := "Answer") := do
  let (s,_) ← loaded x
  let a := Question.answers (← Question.solve s)
  let ref ← resolve s a ⟨("/p/main.thor",0,0),name,none,[]⟩
  Types.types s a ref.site

def query (declarations call : String) (cmd := "build") :=
  input (declarations ++ "\nAnswer::ti.result_type_of(" ++ call ++ ")\n") "" cmd

#guard observed (query work invokeJob) == answer
#guard observed (query work invokeJob "run") == answer
#guard observed (query work invokeJob "vet") == answer
#guard observed (query work "first([]Job{{2,false}},calculate)") == none
#guard observed (query work "first([]Job{},calculate,Result=bool)") == none
#guard observed (query work "first([]Job{},calculate,Result=false)") == none
#guard observed (query scalarDep "pick(1,one)") == number
#guard observed (query (pair ++ invoke) "apply(1,pair)") == some ProbeCases.named
#guard observed (query (pair ++ invoke) "apply(false,pair)") == none
#guard observed (query (idT ++ invoke) "id(apply(2,plus))") == number
#guard observed (query (idT ++ invoke) "id(apply(2,plus,R=bool))") == none
#guard observed (query (idT ++ invoke) "id(apply(true,plus))") == none

-- A type query now requests the selected implementation for review.
-- Deriving a result shape alone still cannot discharge an unsupported body.
#guard (Jobs.sample (query work invokeJob)).isNone
#guard Jobs.out (query idT "id(1)") == Jobs.expected []
#guard ProbeRunCases.badAt ((idT.replace "return x" "return false") ++
  "\nAnswer::ti.result_type_of(id(1))\n") "" "false"

def mainCalls (x : Input) := do
  let (s,cmd) ← loaded x
  let a := Question.answers (← Question.solve s)
  let key ← mainKey s a "/p"
  let code ← Body.routine s a cmd key.1
  return code.calls.length

def inspect := "x:ti.result_type_of(apply(plus(2),plus))=1"
#guard mainCalls (input invoke inspect) == some 0
#guard mainCalls (input invoke inspect "run") == some 0
#guard mainCalls (input invoke inspect "vet") == some 0
#guard mainCalls (input invoke (inspect ++ ";x=plus(x)")) == some 1
#guard mainCalls (input invoke (inspect.replace "plus(2)" "true")) == none
#guard mainCalls (input invoke (inspect.replace "=1" "=true")) == none
#guard mainCalls (input invoke "x:=42;y:ti.result_type_of(apply(x,plus))=7") == some 0
#guard mainCalls (input invoke "x:=42;y:ti.result_type_of(apply(x,plus))=false") == none
#guard mainCalls (input invoke "x:=true;y:ti.result_type_of(apply(x,plus))=7") == none
#guard mainCalls (input invoke "plus:=3;y:ti.result_type_of(apply(2,plus))=7") == none
#guard mainCalls (input invoke "alias::apply;y:ti.result_type_of(alias(2,plus))=7") == some 0

def typedInput := "inspect::proc(cb:proc(n:int)->int,n:int)->int{
  x:ti.result_type_of(test(n,cb))=0; return x
}"
#guard (edges (typed ++ typedInput)).map Prod.fst == some 0
#guard (edges (typed ++ typedInput.replace "n:int)->int,n" "n:int)->bool,n")).isNone
#guard (edges (typed ++ typedInput.replace "test(n,cb)" "test(cb,n)")).isNone

-- Resolve the default in its defining file and any explicit choice
-- in the caller, even when both use the same spelling.
def client (args : String) (provider : String) (cmd := "run") : Input :=
  let source := ti ++ "import c \"calc\"\nChosen::bool\n" ++
    "Answer::ti.result_type_of(c.work(" ++ args ++ "))\nmain::proc(){}\n"
  ⟨"/p",[cmd],[],[],ProbeRunCases.disk source ("package calc\n" ++ provider) ProbeCases.stub⟩
def library := ti ++ "Chosen::int\nhelper::proc(x:int)->int{return x}\n" ++
  "work::proc(x:Chosen,f:proc(Chosen)->Chosen,$R:typeid=ti.result_type_of(f(x)))->R{return f(x)}\n"
#guard observed (client "1,c.helper" library) == number
#guard observed (client "1,c.helper,R=Chosen" library) == none
#guard observed (client "1,c.helper,R=c.Chosen" library) == number
#guard observed (client "R=int,f=c.helper,x=3" library "vet") == number
#guard observed (client "1,c.helper" (library.replace "Chosen::int" "")) == none
#guard observed (client "1,c.helper" (library.replace "work::" "@private work::")) == none
#guard observed (client "1,c.helper" (library.replace "Chosen::" "@private Chosen::")) == number
#guard observed (client "1,c.helper,R=c.Chosen" (library.replace "Chosen::" "@private Chosen::")) == none
def reexported := ti ++ pair ++ invoke ++ "work::apply\n"
#guard observed (client "2,c.pair" reexported) == some ProbeCases.named
#guard observed (client "c.pair,2" reexported) == none
#guard observed (client "2,c.pair" (reexported.replace "f(x)" "f(true)")) == none
#guard observed (client "2,c.pair" (reexported.replace "ti.result_type" "bad.result_type")) == none

-- The scanner must not issue a file-level evaluation request for a
-- type default before the application even decides on its use.
def rootsOf (src : String) : Option (List String) := do
  let s ← exampleOf src
  let roots ← Initial.roots s
  roots.mapM fun (x : Initial.Root) => spelling x.unit x.term
#guard rootsOf "f::proc(x:$T,$R:typeid=[call()]T)->R{return {}}" == some []
#guard rootsOf "f::proc(x:int=call())->int{return x}" == some ["call()"]
#guard rootsOf "f::proc(x:[call()]int){}" == some ["call()"]
#guard rootsOf "f::proc(x:[]$T,y:int=call(),$R:typeid=T){}" == some ["call()"]

-- Two ordered queries can have a type even when production fails to
-- instantiate the procedure. This check stops at the signature.
def repeated := ProbeCases.one ++
  "choose::proc(x:$T,cb:$F,$A:typeid=ti.result_type_of(cb(x)),
   $B:typeid=ti.result_type_of(cb(A{})))->B{return {}}"
#guard observed (query repeated "choose(1,one)") == number
#guard observed (query repeated "choose(1,one,A=int,B=int)") == number
#guard observed (query repeated "choose(1,one,A=bool,B=int)") == none
#guard observed (query repeated "choose(1,one,B=bool)") == none
#guard observed (query (repeated.replace "cb(A{})" "cb(x)") "choose(1,one)") == number
#guard observed (query (repeated.replace "cb(x)" "cb(B{})") "choose(1,one)") == none
end Production.Standard.General.Source.Raw.Tests.DependentRequestCases
