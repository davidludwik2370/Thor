import ThorCompositeDelivery

namespace CompositeTests
open ThorCompositeStorage (Ticket Batch perform)
open ThorCompositeSelection (disposition Decl File permit row)
open ThorCompositeMachine (Inputs Context)
open ThorCompositeAssembly (Config Source read emit)
open ThorCompositeBehavior (left right)
open ThorInvokeProgram (Term Program Procedure)
open ThorInvokePlan (Call Profile)
open ThorCompositionPilot (word World)
open ThorExpressions (Pack Out Value)
open ThorInvokePilot (num)
open ThorHelperEffects (close Step)
open ThorHelperCode (Runtime)
open ThorTyped (Site Key)
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 1024

def loc (i : Nat) : Site := ⟨7,i,i+1⟩
def key (i : Nat) : Key := ⟨7,i,0⟩
def initial : World :=
  {state := {memory := {heap := {live := [true]},cells := [(0,[7,8])]}}}
def rt : Runtime := ⟨4,fun _ => 4,ThorHelperCode.localSchedule⟩

-- A real failure with the same numeric label as a pending call.
def hole : ThorHelperFormat.Hole (List Nat) Nat Nat :=
  ⟨fun w => .ok (w++[1]) 42,fun a w => .ok (w++[2]) a,
   fun w => .ok (w++[3]) (-1),100,4,
   fun _ w => .ok (w++[4]) ⟨[],[],[]⟩,{},fun _ w => w++[5]⟩
def field (h := hole) :=
  ThorHelperFormat.run (ThorHelperFormat.emit (.field h)) []
example : field hole = .leave 1 [1,2,3,5] := by decide +kernel
example : field {hole with width := fun w => .leave 4 (w++[3])} =
    .leave 4 [1,2,3] := by decide +kernel
example : field {hole with width := fun w => .ok (w++[3]) 1, render := fun _ w => .leave 4 (w++[4])} = .leave 4 [1,2,3,4] := by decide +kernel
example : ThorHelperCode.execute rt (.integer .div 4 0) (0 : Nat) = .leave 1 0 := by decide +kernel
example : ThorHelperCode.finish [] 4 (.ok (0 : Nat) [num 1]) = .leave 1 0 := by decide +kernel
example : ThorHelperCode.finish [] 4 (.leave 4 (0 : Nat)) = .leave 4 0 := by decide +kernel

-- ABI widths and storage rights are checked before the first write.
def ticket (i e : Nat) : Ticket := ⟨i,e,.bytes,true⟩
def store (epoch off : Nat) (xs : List Int) : ThorPermitStorage.Store :=
  ⟨{atSite := loc 3, declaration := loc 2, cell := ⟨.wrap "[]" word,.fresh⟩,
    parts := [.index],kind := .write,source := .input,ref := ⟨9,epoch,.bytes,off,xs.length,true⟩},xs⟩
def batch (e : Nat) : Batch :=
  ⟨false,fun _ _ => none,[ticket 9 1],[store 1 0 [10,20],store e 1 [11]]⟩
def result (b : Batch) (w := initial) :=
  (perform true b w).map fun u => ThorPlaceMemory.cells u 0
example : result (batch 1) = some [10,11] := by decide +kernel
example : result {batch 1 with stores := (batch 1).stores.reverse} = some [10,20] := by decide +kernel
example : result (batch 0) = none := by decide +kernel
example : result {batch 1 with pureFn := true} = none := by decide +kernel
example : result {batch 1 with stores := [store 1 1 [1,2]]} = none := by decide +kernel
example : result {batch 1 with stores := [{store 1 0 [1] with data := []}]} = none := by decide +kernel
def retired : World :=
  {state := {memory := {heap := {live := [true,false]},cells := [(0,[7,8]),(1,[2,3])]}}}
example : result {batch 0 with tickets := [ticket 9 1,ticket 9 0],stores := [store 0 0 [8]]} retired =
    none := by decide +kernel
example : result {batch 1 with tickets := [ticket 9 1,ticket 9 1]} retired = none := by decide +kernel
example : result {batch 1 with tickets := []} = none := by decide +kernel

-- Reclassifying a contextual occurrence as a syntactic form loses the role.
example : disposition (.contextual "effect/unclassified" "Other") = .unresolved := by decide +kernel
example : disposition (.contextual "boundary/bad" "Bad_Expr") = .malformed := by decide +kernel
example : disposition (.contextual "syntax/external" "ForeignBlock") = .external := by decide +kernel
example : disposition (.contextual "annotation/phase" "#run") = .classified := by decide +kernel
example : disposition (.contextual "annotation/phase" "Other") = .unknown := by decide +kernel
example : disposition (.syntaxForm .packet "Other") = .unresolved := by decide +kernel

def cfg : ThorProjectConfig.Config := ⟨"linux","amd64","app",false,[]⟩
def ctx : Context := ⟨⟨cfg,[],[],["app"]⟩,rt,fun t x y => t+x+y⟩
def prof : Profile := {args := [],results := [word]}
def call (i : Nat) : Call := ⟨loc 20,.direct (key i),prof,[],[],[]⟩
def hdr : ThorInvokeFrame.Header := {profile := prof,cfg := {},results := [(("r",0),num 0)]}
def inner (v : Int) : Program (Inputs 0) :=
  [(key 2,⟨hdr,fun _ => .exec (.give (loc 2) (.values [num v]))⟩)]
def apply (op : Inputs 1) : Term (Inputs 1) := .apply (.inl (.inl op)) (.values [])
def outer (x : Term (Inputs 1)) : Procedure (Inputs 1) :=
  ⟨hdr,fun _ =>
    let addr : Term (Inputs 1) := ThorPlaceOps.localAt (loc 4) word ⟨0,0,1,true⟩
    let mark := fun (v : Int) => ThorRegionCode.Stmt.exec (.assign
      ⟨loc 4,[⟨loc 4,(("dest",0),word),1,some addr⟩],.values [num v]⟩)
    .deferred (mark 61) (.seq (mark 11) (.exec (.give (loc 5) x)))⟩
def entry (v : Int) : Decl 1 :=
  ⟨key 1,1,[],.skip,fun _ => outer (apply (.inr (inner v,call 2)))⟩
def unit (v : Int) : File 1 :=
  ⟨"a.thor",false,none,{},.branch (.os "linux") (.rows [entry v]) (.rows [entry 0])⟩
def config (jobs : ThorProjectProgram.Jobs) : Config :=
  ⟨ctx,jobs,fun _ => true,⟨[],true,fun _ => none⟩,[]⟩
def specimen : Source 1 := ⟨[unit 42],call 1⟩
def summary (x : Out World) :=
  match x with
  | .ok w vs => (0,vs,ThorPlaceMemory.cells w 0)
  | .leave k w => (k,[],ThorPlaceMemory.cells w 0)
  | .diverge w => (99,[],ThorPlaceMemory.cells w 0)
def run (native : Bool) (ds : Program (Inputs 1)) (l d : Nat) :=
  let u : ThorCompositeAssembly.Unit 1 := ⟨[],ds,call 1⟩
  let e := ThorCompositeMachine.engines ctx 1
  if native then summary (ThorCompositeMachine.machine e.step ctx.math
    (ThorInvokeProgram.compile e.emit u.graph) (ThorInvokeProgram.prepare u.entry) [] initial l d)
  else summary (ThorCompositeMachine.original e.read ctx.math ds u.entry [] initial l d)
def chain (v : Int) : Program (Inputs 1) :=
  [(key 1,outer (.apply (.inl (.inr (call 3))) (.values []))),(key 3,(entry v).make [])]
example : run false (chain 42) 1 0 = (4,[],[7,8]) := by decide +kernel
example : run true (chain 42) 1 1 = (4,[],[11,8]) := by decide +kernel
example : run true (chain 42) 1 2 = (0,[num 42],[61,8]) := by decide +kernel
example : run false (chain 42) 0 2 = (0,[num 42],[61,8]) := by decide +kernel
example : run true (chain 99) 1 2 ≠ run false (chain 42) 1 2 := by decide +kernel

-- Compose real file selection with a specialized permission-checked
-- call. Stale lexical context in the saved input must be ignored.
def origin : ThorTyped.Key := key 1
def arg : ThorFrontInfer.Actual := ⟨(1,0),word,none,false⟩
def generic : ThorElabRank.Template := {
  origin, family := 1, formals := [⟨"x",.bind "T",.required⟩],
  results := [("m",.use "T")], parameters := [{name := "T"}] }
def choice : ThorElabRank.Choice :=
  ⟨generic,[("T",word)],[⟨⟨"x",.bind "T",.required⟩,[arg]⟩],1,[word],[word]⟩
def effect : ThorElabSpecialize.Effects := {pureFn := true}
def request : ThorElabProgram.Request := {
  scope := ⟨⟨10,0⟩,[],[]⟩
  catalog := [], name := "wrong", explicit := [], actuals := [arg]
  site := loc 1, effects := fun _ => effect, statics := fun _ => [], defaults := fun _ => []
  original := [], pack := fun _ _ => none, saved := [((1,0),num 42)] }
def scalar : ThorPermitContract.Interface := ⟨[],[],[],false⟩
def node : ThorPermitGraph.Node :=
  let code := ThorElabProgram.instanceOf effect [] choice (fun _ => ThorInvokePilot.echo.body)
  ⟨loc 2,code,[⟨fun _ => ⟨0,.bytes,0,0,false,false⟩,{},.leave (loc 3) ⟨true,[],[]⟩⟩],[],0⟩
def runInput : ThorStageProgram.Input := {
  db := fun _ => some scalar, shapes := fun _ => none, nodes := [node], abi := ⟨{},16⟩
  table := [],types := [], request,lib := fun x y z => x+y+z,initial := initial
  result := ⟨word,.raw 1,none⟩,resources := {limit := 128,produced := 9},loops := 0,calls := 1 }
def lib : ThorProjectUnits.File := {
  id := 7, dir := ["app"], packageName := "app"
  items := .rows [{name := "keep",pos := 1,meaning := .function [] [],templates := [generic]}] }
def ws := {ctx.workspace with files := [lib]}
def point : ThorProjectProgram.Site :=
  ⟨ThorProjectUnits.compileFile cfg [] lib,[],⟨none,"keep"⟩⟩
def k : ThorStageCache.Key := {
  env := ⟨.normal,false,[1],[1],[[2]],[[3]],1⟩
  facts := {site := loc 1,explicitRun := true,pureFn := true}
  callee := key 1, profile := {args := [word],results := [word], pureFn := true}
  arguments := [num 42],captures := [],root := [1],units := [⟨[1],[10],[],[]⟩]
  files := [], regions := [([1],{})] }
def warm : ThorCompositeStage.History :=
  ⟨[⟨k,none,true,true⟩],true,fun _ => some ⟨k,⟨word,.raw 1,[42]⟩⟩⟩
def cold : ThorCompositeStage.History := ⟨[],false,fun _ => none⟩
def settings (h := warm) (i := runInput) : Config :=
  {config (fun _ => (point,i)) with engine := {ctx with workspace := ws}, history := h,pool := [[-9]]}
def withEntry (x : Decl 1) : Source 1 :=
  ⟨[{unit 42 with tree := .rows [x]}],call 1⟩
def staged : Decl 1 := {entry 0 with
  uses := [.contextual "annotation/phase" "#run"]
  stages := .visit ⟨k.facts,k⟩
  make := fun vs =>
    let n := match vs with
      | [(_,some v)] => v.data.headD (-10)
      | _ => -11
    (entry n).make [] }
def answer (b : Bool) (c : Config) (s : Source 1) :=
  if b then (emit c s).map fun o => summary (right c o ([],initial) 1 3)
  else (read c s).map fun u => summary (left c u ([],initial) 1 3)
example : (ThorCompositeProject.source ws point runInput).isSome = true := by decide +kernel
example : ThorCompositeStage.present (ThorCompositeAssembly.prepareStages (n := 1) (settings warm) []) k =
  true := by decide +kernel
example : answer true (settings warm) specimen = some (0,[num 42],[61,8]) := by decide +kernel
example : answer true (settings warm) (withEntry staged) = some (0,[num 42],[61,8]) := by decide +kernel
example : answer false (settings cold) (withEntry staged) = some (0,[num 42],[61,8]) := by decide +kernel

-- A hit, eviction, miss or substituted candidate may never change the
-- initializer, conceal a failed permission check, or force an inactive job.
def evict := {warm with reads := warm.reads ++ [(⟨k,none,true,false⟩ : ThorStageCache.Read)]}
def badPacket := {warm with index := fun _ => some ⟨k,⟨word,.raw 1,[17]⟩⟩}
example : answer true (settings cold) (withEntry staged) = some (0,[num 42],[61,8]) := by decide +kernel
example : answer true (settings badPacket) (withEntry staged) = some (0,[num 42],[61,8]) := by decide +kernel
example : answer true (settings evict) (withEntry staged) = some (0,[num 42],[61,8]) := by decide +kernel
example : answer true (settings warm {runInput with calls := 0}) (withEntry staged) = none := by decide +kernel
example : answer true (settings warm {runInput with db := fun _ => none}) (withEntry staged) =
    none := by decide +kernel
def badJob := {staged with stages := .visit ⟨k.facts,{k with arguments := [num 17]}⟩}
example : answer true (settings warm) (withEntry badJob) = none := by decide +kernel
def bad := {badJob with uses := [.syntaxForm .packet "Other"]}
def choiceFile (b : Bool) : File 1 :=
  {unit 0 with tree := .branch (.literal b) (.rows [entry 9]) (.rows [bad])}
example : answer true (settings warm) ⟨[choiceFile true],call 1⟩ = some (0,[num 9],[61,8]) := by decide +kernel
example : answer true (settings warm) ⟨[choiceFile false],call 1⟩ = none := by decide +kernel
example : answer true (settings warm) ⟨[unit 0,unit 7],call 1⟩ = none := by decide +kernel
example : answer true (settings warm) ⟨[{unit 0 with header := {ignored := true}},unit 7],call 1⟩ =
    some (0,[num 7],[61,8]) := by decide +kernel
example : answer true (settings warm) ⟨[unit 7],call 2⟩ = none := by decide +kernel
example : answer true (settings warm) (withEntry {entry 7 with uses := [.syntaxForm .packet "Other"]}) =
    none := by decide +kernel

-- Matching user-visible ABI but missing arguments and registration errors.
def unary (d : ThorInvokePlan.Default) :=
  let p := {prof with args := [word]}
  let u : ThorCompositeAssembly.Unit 1 :=
    ⟨[],[(key 1,{(entry 0).make [] with header := {hdr with profile := p}})],
      {call 1 with profile := p,formals := [⟨"x",word,d⟩]}⟩
  (ThorCompositeAssembly.accepts u,ThorCompositeAssembly.linked (ThorCompositeAssembly.lower (settings warm) u))
example : unary .required = (false,false) := by decide +kernel
example : unary (.constant (num 1)) = (true,true) := by decide +kernel
example : unary (.constant (ThorExpressions.bit true)) = (false,false) := by decide +kernel
example : unary (.callerDefault .whole) = (false,false) := by decide +kernel
example : ThorCompositeAssembly.header {hdr with results := []} prof = false := by decide +kernel
example : ThorCompositeAssembly.header {hdr with promoted := true} prof = false := by decide +kernel

-- An imported call receives live operands, never the earlier staging
-- packet. Its activation must also see the caller's current memory.
def imported (b : Bool) (d : Nat) (x : Int) :=
  summary (ThorCompositeProject.live b ws ⟨point,runInput,⟨[word],[word]⟩⟩ [num x] initial 1 d)
example : imported false 1 77 = (0,[num 77],[7,8]) := by decide +kernel
example : imported true 1 77 = (0,[num 77],[7,8]) := by decide +kernel
example : imported true 0 77 = (4,[],[7,8]) := by decide +kernel

-- Vary both observation axes independently inside an enclosing defer.
def counter (count : Nat) : Program (Inputs 0) :=
  [(key 2,⟨hdr,fun _ =>
    .seq (.loop ⟨loc 8,17,none⟩ (fun i => .values [ThorExpressions.bit (i < count)]) .skip .skip)
      (.exec (.give (loc 3) (.values [num 33])))⟩)]
def testLoop (count l d : Nat) (b : Bool) :=
  let ds := [(key 1,outer (.apply (.inl (.inr (call 3))) (.values []))),
             (key 3,outer (apply (.inr (counter count,call 2))))]
  run b ds l d
example : testLoop 1 1 2 true = (4,[],[11,8]) := by decide +kernel
example : testLoop 1 2 2 true = (0,[num 33],[61,8]) := by decide +kernel

-- A printed expression inside a real compiled call. The token reader
-- must preserve operand order, the helper result and cleanup scheduling.
def printed : ThorCompositePrint.Context :=
  {atom := fun s => .helper (.int .add (if s == "x" then 11 else 4) 0)
   op := fun _ a b => match a,b with
     | .inr (.integer i),.inr (.integer j) => .helper (.int .sub i j)
     | _,_ => .helper (.int .div 0 0)
   skip := fun _ _ => none
   release := fun _ w => w
   store := fun r w => match r with
     | .inr (.integer v) => .ok w [num v]
     | _ => .leave 1 w}
def printedCall (a b : String) :=
  let expr : ThorCompositePrint.Fragment ThorPrintSyntax.Form :=
    ⟨⟨[],[word]⟩,fun _ => printed,["x","y"],.binary "-" 6 (.atom a) (.atom b)⟩
  outer (apply (.inl (.inr (.inr (.inr expr)))))
example : run true [(key 1,printedCall "x" "y")] 1 1 = (0,[num 7],[61,8]) := by decide +kernel
example : run false [(key 1,printedCall "y" "x")] 1 1 = (0,[num (-7)],[61,8]) := by decide +kernel
def statement := ThorInput.word "defer delete(x); defer delete(y); return (x-y);"
example : ThorPrintExecution.parse statement =
    some (["x","y"],.binary "-" (.atom "x") (.atom "y")) := by decide +kernel
example : ThorPrintExecution.parse statement ≠
    some (["y","x"],.binary "-" (.atom "x") (.atom "y")) := by decide +kernel

open ThorCompositePublication (check lookup)
def lhs := ThorPrintSyntax.Expr.binary "-" (.atom "x") (.atom "y")
def good : ThorCompositePublication.Entry := (["x","y"],lhs,statement)
def wrongOrder : ThorCompositePublication.Entry := (["y","x"],lhs,statement)
def wrongOperand : ThorCompositePublication.Entry :=
  (["x","y"],lhs,ThorInput.word "defer delete(x); defer delete(y); return (y-x);")
def wrongExit : ThorCompositePublication.Entry :=
  (["x","y"],lhs,ThorInput.word "defer delete(x); defer delete(y); return (x-y); return 8;")
example : check [good,good] = true := by decide +kernel
example : check [good,wrongOrder] = false := by decide +kernel
example : check [wrongOperand,good] = false := by decide +kernel
example : check [good,wrongExit] = false := by decide +kernel
def tokens := ThorPrintSyntax.print (.binary "-" 6 (.atom "x") (.atom "y"))
example : lookup [good] ["x","y"] tokens = some statement := by decide +kernel
example : lookup [good] ["y","x"] tokens = none := by decide +kernel
def executeBytes (xs : List ThorCompositePublication.Entry) :=
  let u : ThorCompositeAssembly.Unit 1 := ⟨[],[(key 1,printedCall "x" "y")],call 1⟩
  let c := settings cold
  summary (ThorCompositePublication.observe (lookup xs) c (ThorCompositeAssembly.lower c u) ([],initial) 1 2)
example : executeBytes [good] = (0,[num 7],[61,8]) := by decide +kernel
-- Removing the actual admission test would run the substituted expression.
example : executeBytes [wrongOperand] = (0,[num (-7)],[61,8]) := by decide +kernel

def frozen : ThorStageSnapshot.Frozen :=
  ⟨.record "Rows" .endArgs,.pair (.ref ⟨.slice,2,1,2,false⟩ (.raw 2))
    (.ref ⟨.dynamic,2,1,7,false⟩ (.raw 2)),[1,2,3,4]⟩
def repeated : ThorStageSchedule.Stream :=
  [(loc 1,.ready (.constructor frozen)),(loc 1,.residual),
    (loc 1,.ready (.literal ⟨word,.raw 1,[11]⟩)),(loc 1,.ready (.constructor frozen))]
example : ThorCompositeEvidence.addresses repeated [[99],[22]] = [2,3,4,5] := by decide +kernel
example : ThorCompositeAssembly.restore repeated [[99],[22]] =
    some [(loc 1,some frozen),(loc 1,none),(loc 1,some ⟨word,.raw 1,[11]⟩),(loc 1,some frozen)] :=
  by decide +kernel
example : ThorCompositeAssembly.restore ((loc 1,.pending)::repeated) [] = none := by decide +kernel
example : ThorCompositeEvidence.addresses ((loc 1,.pending)::repeated) [] = [] := by decide +kernel
end CompositeTests

namespace CompositeTests.Delivery
open ThorCompositeDelivery (Need accept readFiles engines)
open ThorPrintOrigins (Origin Fragment)
open ThorPrintBoundary (Output)
open ThorInput (Bytes)
open ThorInvokeProgram (Procedure Program)
open ThorInvokePilot (num)
open ThorCompositionPilot (word)
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 1024

def img : ThorPrintOrigins.Image := fun _ => statement
def site (i : Nat) : Origin := ("a.thor",i,i+1,false)
def part (i : Nat) (b : Bytes) : Fragment :=
  .wrap "ret" (site i) (.generated "a.thor" i (i+1) b)
def out (name : String) (f : Fragment) : Output := ("pkg",name,f)
def shape : ThorPrintSyntax.Form := .binary "-" 6 (.atom "x") (.atom "y")
def need (i start : Nat) : Need :=
  (("pkg","a.odin",start,start+statement.length,site i),["x","y"],shape)
def ns := [need 1 0,need 2 statement.length]
def forms (x y : Fragment) := [out "a.odin" (.concat x y)]
def one := part 1 statement
def two := Fragment.wrap "ret" (site 2) (.copy "a.thor" 0 statement.length)
def files := forms one two

example : accept img "ret" files ns = true := by decide +kernel
example : accept img "other" files ns = false := by decide +kernel
example : accept img "ret" (forms two one) ns = false := by decide +kernel
example : accept img "ret" files [need 1 0] = false := by decide +kernel
example : accept img "ret" [out "a.odin" one] ns = false := by decide +kernel
example : accept img "ret" [out "a.odin" one,out "a.odin" two] [need 1 0,need 2 0] =
    false := by decide +kernel
example : accept img "ret" [out "b.odin" one] [need 1 0] = false := by decide +kernel
example : accept img "ret" [out "a.odin" (.wrap "ret" (site 2) one)] [need 1 0,need 2 0] =
    false := by decide +kernel
example : accept img "ret" (forms one (part 2 wrongOperand.2.2)) ns = false := by decide +kernel
example : accept img "ret" (forms one (part 2
    (ThorInput.word "defer delete(y); defer delete(x); return (x-y);"))) ns = false := by decide +kernel
example : accept img "ret" (forms one (part 2 (statement.drop 1))) ns = false := by decide +kernel
example : accept img "ret" (forms one two) [need 1 0,need 2 0] = false := by decide +kernel
example : accept (fun _ => wrongOperand.2.2) "ret" files ns = false := by decide +kernel
example : accept img "ret" files [] = false := by decide +kernel

-- Selecting the second slot must never reuse the first slot, even if
-- the first still has exactly the expected expression and cleanup order.
def instruction (i : Fin ns.length) : ThorCompositeDelivery.In ns.length 0 :=
  .inr (.inr (.inr (⟨[],[word]⟩,fun _ => printed,i)))
def inner (i : Fin ns.length) : Program (ThorCompositeDelivery.In ns.length 0) :=
  [(key 2,⟨hdr,fun _ => .exec (.give (loc 6)
    (.apply (.inl (.inl (instruction i))) (.values [])))⟩)]
def nested (i : Fin ns.length) : Program (ThorCompositeDelivery.In ns.length 1) :=
  [(key 1,⟨hdr,fun _ => .exec (.give (loc 5)
    (.apply (.inl (.inl (.inr (inner i,call 2)))) (.values [])))⟩)]
def invoke (fs : List Output) (i : Fin ns.length) :=
  let p := engines ctx ns (readFiles img "ret" fs) 1
  summary (ThorCompositeMachine.machine p.step ctx.math
    (ThorInvokeProgram.compile p.emit (nested i)) (ThorInvokeProgram.prepare (call 1)) [] initial 1 2)
example : invoke files ⟨1,by decide⟩ = (0,[num 7],[7,8]) := by decide +kernel
example : invoke (forms one (part 2 wrongOperand.2.2)) ⟨0,by decide⟩ = (0,[num 7],[7,8]) := by decide +kernel
example : invoke (forms one (part 2 wrongOperand.2.2)) ⟨1,by decide⟩ = (0,[num (-7)],[7,8]) := by decide +kernel
example : invoke [out "a.odin" one] ⟨1,by decide⟩ = (1,[],[7,8]) := by decide +kernel
end CompositeTests.Delivery
