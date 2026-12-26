import ThorStageProgram

/- Core 8.9. The fixed cases include well-typed wrong lowerings.
   No oracle is taken from the compiler under test. -/
namespace StageTests
open ThorStageDemand
open ThorStageExecute
open ThorStagePlan
open ThorStageSnapshot
open ThorStageMaterial
open ThorStageCache (Key Packet)
open ThorStageProgram (Input evaluate)
open ThorCompositionPilot (word)
open ThorInvokePilot (num)
open ThorTyped (Site)
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 1024

def loc (i : Nat) : Site := ⟨1,i,i+1⟩
def bare : Facts := {site := loc 1}
def forcedSite : Facts := {bare with explicitRun := true}
def fnSite : Facts := {bare with pureFn := true}
def task (i : Nat) (forced : Bool := false) : Plan Nat :=
  .visit ⟨{site := loc i, explicitRun := forced},i⟩
def visits (p : Plan Nat) := (discover p false []).map Job.arg
def branch (a b : Option Bool) := Plan.branch (task 0) a
    (.seq (task 1) (.branch (task 2 true) b (task 3) (task 4 true)))
    (.seq (task 5 true) (task 6))

example : visits (.quote (task 1 true)) = [] := by decide +kernel
example : visits (lazy (task 0) false (some false) (task 1 true)) = [0] := by decide +kernel
example : visits (lazy (task 0) true (some true) (task 1 true)) = [0] := by decide +kernel
example : visits (lazy (task 0) true none (task 1 true)) = [0,1] := by decide +kernel
example : visits (lazy (task 0) true none (task 1)) = [0] := by decide +kernel
example : visits (alternatives (task 9 true)
    [(task 0,none,task 1 true),(task 2 true,some true,task 3 true)]) = [0,1,2,3] := by decide +kernel
example : visits (.seq (task 0 true) (task 0 true)) = [0,0] := by decide +kernel
example : preparation forcedSite = .refuse .preparation := by decide +kernel
example : preparation bare = .deferCall := by decide +kernel
example : preparation fnSite = .refuse .preparation := by decide +kernel
example : preparation {bare with constant := true} = .refuse .preparation := by decide +kernel
example : select {mode := .override} {forcedSite with barrier := true,clean := false} =
    .refuse .effect := by decide +kernel
example : select {mode := .override} {forcedSite with barrier := true} = .start := by decide +kernel
example : select {mode := .aggressive} {forcedSite with barrier := true} =
    .refuse .runtime := by decide +kernel
example : select {mode := .aggressive} {bare with noAlloc := false} =
    .deferCall := by decide +kernel
example : select {mode := .override} {bare with family := .text} =
    .deferCall := by decide +kernel
example : select {mode := .required} {fnSite with constant := true} = .start := by decide +kernel
example : select {mode := .normal,debug := true} fnSite = .deferCall := by decide +kernel
example : select {mode := .normal,debug := true} forcedSite = .start := by decide +kernel
example : select {host := false} forcedSite = .refuse .target := by decide +kernel
example : select {} {forcedSite with single := false} = .refuse .arity := by decide +kernel
example : select {} {forcedSite with known := false} = .refuse .unknown := by decide +kernel
example : select {} {forcedSite with family := .opaque} = .refuse .result := by decide +kernel
example : select {} {forcedSite with resolved := false} = .refuse .unresolved := by decide +kernel

def row : Meta := ⟨.slice,2,1,2,false⟩
def reserved : Meta := ⟨.dynamic,2,1,7,false⟩
def wrap (m : Meta) : Shape := .ref m (.raw (m.stride*m.len))
def rows := Shape.pair (wrap row) (wrap reserved)
def recTy := ThorFrontInfer.Ty.record "Rows" .endArgs
def sample : Frozen := ⟨recTy,rows,[1,2,3,4]⟩
def rebuilt := allocate sample [[9]]
def twice := allocate sample rebuilt.2
def readBack (v : Frozen) (p : List (List Int)) :=
  let x := allocate v p
  capture (table x.2) v.shape x.1
def empty (nil : Bool) := wrap {row with len := 0, capacity := 0,nil}
def zst := wrap ⟨.dynamic,4,0,9,true⟩
def text := wrap {row with kind := .text}
def big := wrap {row with kind := .number}
example : well zst = true := by decide +kernel
example : well (wrap {reserved with capacity := 1}) = false := by decide +kernel
example : well (wrap {reserved with nil := true}) = false := by decide +kernel
example : well (wrap {row with capacity := 4}) = false := by decide +kernel
example : well (wrap {row with kind := .text,stride := 2}) = false := by decide +kernel
example : well (.ref row (.raw 1)) = false := by decide +kernel
example : count (empty true) = 0 ∧ count (empty false) = 1 := by decide +kernel
example : readBack ⟨recTy,zst,[]⟩ [] = some [] := by decide +kernel
example : build (empty true) [] 0 ≠ build (empty false) [] 0 := by decide +kernel
example : build (wrap reserved) [9,8] 2 = ⟨[2,0,2,1,1,7],[[9,8]]⟩ := by decide +kernel
example : view (table [[70,1,2,80]]) row [0,1,2,1,0] = some [1,2] := by decide +kernel
example : view (table [[70,1,2,80]]) row [0,3,2,1,0] = none := by decide +kernel
example : view (table [[70,1,2,80]]) row [0,-1,2,1,0] = none := by decide +kernel
example : view (table [[1,2]]) row [0,0,2,1,2] = none := by decide +kernel
example : view (table [[1,2]]) row [0,0,2,1,0,0] = none := by decide +kernel
example : view (table [[1,2]]) reserved [0,0,2,1,0,2] = none := by decide +kernel
example : view (table [[1,2]]) reserved [0,0,2,1,0,7] = some [1,2] := by decide +kernel
example : view (table [[1,2]]) row [-1,0,2,1,0] = none := by decide +kernel
example : capture (table [[1,2],[3,4]]) rows
    [0,0,2,1,1, 0,0,2,1,1,7] = some [1,2,1,2] := by decide +kernel
example : write (table [[1,2]]) rows [0,0,2,1,1, 1,0,2,1,1,7] [99] = none := by decide +kernel
example : readBack sample [[777]] = some [1,2,3,4] := by decide +kernel
example : rebuilt = ([1,0,2,1,1, 2,0,2,1,1,7],[[9],[1,2],[3,4]]) := by decide +kernel
example : twice.1 = [3,0,2,1,1, 4,0,2,1,1,7] := by decide +kernel
example : capture (table twice.2) rows (twice.1.set 5 3) ≠ some sample.data := by decide +kernel
example : capture (table twice.2) rows (twice.1.set 10 2) = none := by decide +kernel
example : capture (table (twice.2.set 1 [99,77])) rows twice.1 = some sample.data := by decide +kernel
example : emit true sample = none := by decide +kernel
example : emit false sample = some (.constructor sample) := by decide +kernel
example : emit false {sample with data := [1,2,3]} = none := by decide +kernel
example : static text ∧ static big ∧ static (.pair text text) := by decide +kernel
example : static (.pair text big) = false ∧ static rows = false := by decide +kernel
def nested : Frozen :=
  ⟨recTy,.ref ⟨.slice,2,5,2,false⟩ (.pair (wrap row) (wrap row)),[1,2,1,2]⟩
example : (allocate nested []).2 = [[1,0,2,1,1, 2,0,2,1,1],[1,2],[1,2]] := by decide +kernel
example : readBack nested [[1]] = some nested.data := by decide +kernel
example : execute [] (.constructor nested) = (some nested,(allocate nested []).2) := by decide +kernel

deriving instance DecidableEq for Except

def world : ThorCompositionPilot.World := {state := {}}
def result : Spec := {ty := word,shape := .raw 1}
def enough : Resources := {limit := 128,produced := 9}
def answer : Frozen := ⟨word,.raw 1,[42]⟩
def success : Answer := some (.ok answer)
def observe (r : Resources) := attempt true result r (.ok world [num 42])
def stageOne (a : Answer) := stage {} forcedSite true (fun _ => a)
example : observe enough = success := by decide +kernel
example : stageOne success = .ready (.literal answer) := by decide +kernel
example : stageOne none = .pending := by decide +kernel
example : stageOne (some (.error .malformed)) = .error (loc 1) .malformed := by decide +kernel
example : stage {} forcedSite false (fun _ => success) = .error (loc 1) .preparation := by decide +kernel
example : stage {mode := .aggressive} bare false (fun _ => success) = .residual := by decide +kernel
example : stageOne (observe {enough with cancelled := true}) = .error (loc 1) .failed := by decide +kernel
example : stageOne (observe {enough with crashed := true}) = .error (loc 1) .failed := by decide +kernel
example : stageOne (observe {enough with malformed := true}) = .error (loc 1) .malformed := by decide +kernel
example : stageOne (observe {enough with elapsed := 99,deadline := 0}) =
    .ready (.literal answer) := by decide +kernel
example : attempt true result enough (.leave 1 world) = some (.error .failed) := by decide +kernel
example : attempt true result enough (.leave 4 world) = none := by decide +kernel
example : attempt true result enough (.diverge world) = none := by decide +kernel
example : attempt true result enough (.ok world [num 42,num 1]) = some (.error .malformed) := by decide +kernel
example : attempt true result enough (.ok world []) = some (.error .malformed) := by decide +kernel
example : attempt true {result with optionalTail := some word} enough (.ok world [num 42,num 1]) =
    success := by decide +kernel
example : attempt true {result with shape := .raw 2} enough (.ok world [num 42]) =
    some (.error .malformed) := by decide +kernel
example : attempt true result enough (.ok world [ThorExpressions.bit false]) =
    some (.error .malformed) := by decide +kernel
example : stageOne (some (.ok sample)) = .error (loc 1) .malformed := by decide +kernel
example : stage {} {forcedSite with family := .owned,constant := true} true
    (fun _ => some (.ok sample)) = .error (loc 1) .constant := by decide +kernel


-- Key, cache transport, observed absence and manifest closure.
def policy : ThorReuse.Env := ⟨.normal,false,[1],[1],[[2]],[[3]],1⟩
def units : List ThorReuse.Unit :=
  [⟨[1],[10],[[2]],[]⟩,⟨[2],[20],[[3]],[]⟩,⟨[3],[30],[],[[4]]⟩]
def identity : Key := {
  env := policy, facts := {forcedSite with pureFn := true}, callee := ⟨7,1,0⟩
  profile := {args := [word],results := [word], pureFn := true}
  arguments := [num 42], captures := [[9]], root := [1],units
  files := [([4],none)], regions := [([1],{}),([2],{}),([3],{})] }
def packet : Packet := ⟨identity,answer⟩
def store := ThorStageCache.publish [] identity success
def changed (k : Key) := ThorStageCache.lookup store k (some packet)
def bad (v : Frozen) := ThorStageCache.lookup store identity (some ⟨identity,v⟩)
example : store = [packet] := by decide +kernel
example : changed identity = some answer := by decide +kernel
example : bad {answer with data := [41]} = none := by decide +kernel
example : bad {answer with data := []} = none := by decide +kernel
example : bad {answer with ty := recTy} = none := by decide +kernel
example : bad {answer with shape := .pair (.raw 0) (.raw 1)} = none := by decide +kernel
example : ThorStageCache.publish [] identity none = [] := by decide +kernel
example : ThorStageCache.publish [] identity (some (.error .timeout)) = [] := by decide +kernel
example : ThorStageCache.complete identity = true := by decide +kernel
example : ThorStageCache.complete {identity with regions := identity.regions.take 2} =
    false := by decide +kernel
example : ThorStageCache.complete {identity with regions := ([3],{}) :: identity.regions} =
    false := by decide +kernel
example : ThorStageCache.complete {identity with regions := ([4],{}) :: identity.regions} =
    false := by decide +kernel
example : changed {identity with regions := [([1],{}),([2],{}),([3],{checked := false})]} =
    none := by decide +kernel
example : ThorStageCache.complete {identity with units := units.take 2} = false := by decide +kernel
example : ThorStageCache.complete {identity with files := []} = false := by decide +kernel
example : ThorStageCache.complete {identity with units := units ++ units} = false := by decide +kernel
example : ThorStageCache.complete {identity with files := [([4],none),([4],some [])]} =
  false := by decide +kernel
example : ThorStageCache.complete {identity with root := [0]} = false := by decide +kernel
example : ThorStageCache.complete {identity with env := {policy with target := [9]}} =
  false := by decide +kernel
example : ThorStageCache.fetch store identity (some packet) (fun _ => none) = success := by decide +kernel
example : ThorStageCache.fetch [] identity (some packet) (fun _ => none) = none := by decide +kernel
example : ThorStageCache.fetch store identity none (fun _ => none) = none := by decide +kernel
def next := {identity with arguments := [num 99]}
def packet2 : Packet := ⟨next,{answer with data := [99]}⟩
example : ThorStageSchedule.batch [identity,next] [packet,packet2] = true := by decide +kernel
example : ThorStageSchedule.batch [identity,next] [packet2,packet] = false := by decide +kernel
example : ThorStageSchedule.batch [identity,next] [packet,packet] = false := by decide +kernel
example : ThorStageSchedule.batch [identity] [packet,packet2] = false := by decide +kernel
example : ThorStageSchedule.batch [identity,next] [packet] = false := by decide +kernel

-- Generic identity routed through the permission checker, the real
-- formal invocation machine, the scheduler and a two-use warm build.
def origin : ThorTyped.Key := ⟨7,1,3⟩
def arg : ThorFrontInfer.Actual := ⟨(1,0),word,none,false⟩
def generic : ThorElabRank.Template := {
  origin, family := 1, formals := [⟨"x",.bind "T",.required⟩],
  results := [("m",.use "T")], parameters := [{name := "T"}] }
def choice : ThorElabRank.Choice :=
  ⟨generic,[("T",word)],[⟨⟨"x",.bind "T",.required⟩,[arg]⟩],1,[word],[word]⟩
def effect : ThorElabSpecialize.Effects := {pureFn := true}
def call : ThorElabProgram.Request := {
  scope := ⟨⟨7,3⟩,[("keep",(⟨7,3⟩,1),.function [] [])],[]⟩
  catalog := [(origin,[generic])], name := "keep", explicit := [], actuals := [arg]
  site := loc 1, effects := fun _ => effect, statics := fun _ => [], defaults := fun _ => []
  original := [], pack := fun _ _ => none, saved := [((1,0),num 42)] }
def scalar : ThorPermitContract.Interface := ⟨[],[],[],false⟩
def node : ThorPermitGraph.Node :=
  let code := ThorElabProgram.instanceOf effect [] choice (fun _ => ThorInvokePilot.echo.body)
  ⟨loc 2,code,[⟨fun _ => ⟨0,.bytes,0,0,false,false⟩,{},.leave (loc 3) ⟨true,[],[]⟩⟩],[],0⟩
def runInput : Input := {
  db := fun _ => some scalar, shapes := fun _ => none, nodes := [node], abi := ⟨{},16⟩
  table := [],types := [], request := call,lib := fun x y z => x+y+z,initial := world
  result,resources := enough,loops := 0,calls := 1 }
def runWith (k : Key) (i := runInput) := evaluate true (fun _ => i) k
example : evaluate false (fun _ => runInput) identity = success := by decide +kernel
example : runWith identity = success := by decide +kernel
example : runWith identity {runInput with calls := 0} = none := by decide +kernel
example : runWith identity {runInput with calls := 4,loops := 7} = success := by decide +kernel
example : runWith next = some (.error .preparation) := by decide +kernel
example : runWith {identity with callee := origin} = some (.error .preparation) := by decide +kernel
example : runWith identity {runInput with nodes := [{node with exits := []}]} =
    some (.error .preparation) := by decide +kernel
example : runWith identity {runInput with resources := {enough with deadline := 7,elapsed := 7}} =
    some (.error .timeout) := by decide +kernel
def job : Job Key := ⟨identity.facts,identity⟩
def issuedPlan : Plan Key := .seq (.visit job) (.visit job)
def twiceOut := [(loc 1,Result.ready (.literal answer)),(loc 1,Result.ready (.literal answer))]
def scheduled (enabled : Bool) (db : ThorStageCache.Store) (candidate : Option Packet) :=
  ThorStageSchedule.schedule (evaluate true (fun _ => runInput)) (fun _ => true) enabled
    (fun _ => candidate) db (discover issuedPlan false [])
example : scheduled false [] none = twiceOut := by decide +kernel
example : scheduled true [] (some packet) = twiceOut := by decide +kernel
example : scheduled true [packet] (some packet) = twiceOut := by decide +kernel
example : scheduled true [packet] (some {packet with value := {answer with data := [0]}}) =
    twiceOut := by decide +kernel
example : ThorStageSchedule.schedule (fun _ => some (.error .timeout)) (fun _ => true)
    true (fun _ => some packet) [] [job,job] = [(loc 1,.error (loc 1) .timeout)] := by decide +kernel
example : ThorStageSchedule.schedule (fun _ => none) (fun _ => true)
    true (fun _ => some packet) [] [job,job] = [(loc 1,.pending)] := by decide +kernel


-- A required refusal can precede an ill-bound task. Reversing the
-- prefix would need an actual derivation for that task.
def blocked : Job Key := ⟨{identity.facts with barrier := true},identity⟩
def mismatch : Job Key := ⟨identity.facts,next⟩
example : ThorStageProgram.Covered (fun _ => runInput) (fun _ => true) [blocked,mismatch] := by
  rw [ThorStageProgram.Covered]
  constructor <;> intro h <;> exact absurd h (by decide +kernel)
example : ¬ ThorStageProgram.Covered (fun _ => runInput) (fun _ => true) [mismatch,blocked] := by
  rw [ThorStageProgram.Covered]
  intro h
  obtain ⟨p,hp⟩ := h.1 (by decide +kernel)
  have no : ThorStageProgram.checked runInput (ThorStageSchedule.key mismatch) = none := by decide +kernel
  have yes := (ThorStageProgram.admission ..).mpr hp
  rw [no] at yes
  contradiction
example : visits (alternatives (task 9 true)
    [(task 0,none,task 1 true),(task 2 true,some false,task 3 true),
     (task 4 true,some true,task 5 true),(task 6 true,none,task 7 true)]) =
    [0,1,2,4,5] := by decide +kernel

-- Resource observations can change between a hit and a fresh launch.
def late := {runInput with resources := {enough with deadline := 1,elapsed := 2}}
example : ThorStageCache.fetch store identity (some packet) (fun _ => runWith identity late) =
    success := by decide +kernel
example : ThorStageCache.fetch store identity none (fun _ => runWith identity late) =
    some (.error .timeout) := by decide +kernel
example : ThorStageCache.fetch store identity (some {packet with value := {answer with data := [0]}})
    (fun _ => runWith identity late) = some (.error .timeout) := by decide +kernel

-- Observable left effects must run even if the right operand completely
-- determines the result. A failing left operand cannot be discarded.
def inc (v : Bool) : Guard Nat := .effect fun s => some (v,s+1)
def stopNow : Guard Nat := .effect fun _ => none
example : fixed (.logic true stopNow (.literal true)) = some true := by decide +kernel
example : test (.logic true stopNow (.literal true)) 0 = none := by decide +kernel
example : test (.logic false (.literal false) stopNow) 4 = some (false,4) := by decide +kernel
example : test (.logic true (inc false) (inc true)) 4 = some (true,6) := by decide +kernel
example : test (.negate (.logic false (inc false) (inc true))) 4 = some (true,5) := by decide +kernel
