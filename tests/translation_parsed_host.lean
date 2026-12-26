import ThorParsedMaterial
namespace HostTest
open ThorInput (word)
open ThorParsedJobs
open ThorParsedHost
open ThorStageSchedule (Task key)
set_option maxRecDepth 26000
set_option maxHeartbeats 26000000

def settings : Settings := ⟨⟨.normal,false,[1],[1],[],[],2⟩,{},[],{limit := 2048}⟩
def text (s : String) : ThorFrontDiscovery.Image :=
  {disk := [⟨"input","main.thor",word ("package main\n" ++ s ++ "\n")⟩],system := "darwin",arch := "arm64"}
def source (s : String) := "twice :: fn(x: int) -> int { x * 2 }\nmain :: proc(){ " ++ s ++ " }"
def plan (s : String) (o : Settings := settings) := do
  let c ← ThorParsedReview.discover (text s) "input" []
  let fs ← ThorParsedIndex.files c
  let p := ThorSemanticScope.project fs
  let w ← ThorParsedDemand.build c p o []
  return (c,p,w)

def showRow : ThorStageExecute.Result → String
  | .ready (.literal v) => "literal " ++ toString v.data
  | .ready (.constructor v) => "owned " ++ toString v.data
  | .residual => "runtime"
  | .pending => "pending"
  | .error _ why => reprStr why
def output (s : String) (o : Settings := settings) (h : History := cold) := do
  let (c,p,w) ← plan s o
  return (execute c p o h w).map (showRow ∘ Prod.snd)
def programOutput (s : String) := do
  let vs ← interpret true (text s) "input" [] 64 64 settings cold
  return vs.map (showRow ∘ Prod.snd)
def body (b : String) := source ("x := " ++ b)
def fail (s : ThorStageExecute.Resources) : Settings := {settings with events := s}
def other : Settings := {settings with build.target := [99]}
def debug : Settings := {settings with build.debug := true}
def packet (s : String) (o : Settings := settings) : Option ThorStageCache.Packet := do
  let (c,p,w) ← plan s o
  let [j] := ThorStagePlan.demand w | none
  let .ok v ← produce true c p o (key j) | none
  return ⟨key j,v⟩

def historyCheck : Option Bool := do
  let s := body "#run twice(2)"
  let pkt ← packet s
  let second ← packet (body "#run twice(3)")
  let empty ← packet s {settings with inputs := [([1],some [])]}
  let missing ← packet s {settings with inputs := [([1],none)]}
  let k := pkt.key
  let hit := ThorStageCache.lookup [pkt] k (some pkt)
  let changed := {pkt with value := second.value}
  let stale := {k with callee.specialization := k.callee.specialization+1}
  let db : History := ([⟨k,none,true,true⟩],true,fun _ => some pkt)
  let evict : History := (db.1 ++ [⟨k,none,false,false⟩],true,fun _ => some changed)
  return hit == some pkt.value && (ThorStageCache.lookup [] k (some pkt)).isNone &&
    (ThorStageCache.lookup [pkt] k (some changed)).isNone &&
    (ThorStageCache.lookup [pkt] stale (some pkt)).isNone &&
    (ThorStageCache.lookup [pkt] second.key (some pkt)).isNone &&
    (ThorStageCache.lookup [empty] missing.key (some empty)).isNone &&
    output s settings db == output s && output s settings evict == output s &&
    output (body "#run twice(3)") settings db == some ["literal [6]"]
#guard historyCheck == some true

#guard programOutput (body "#run twice(2)") == some ["literal [4]"]
#guard programOutput (body "#run (2+3)") == some ["literal [5]"]
#guard programOutput (body "twice(4)") == some ["literal [8]"]
#guard programOutput (body "#runtime twice(2)") == some ["runtime"]
#guard programOutput (body "#run []int{1,2}") == some ["owned [1, 2]"]
#guard programOutput (body "false && #run (2<3)") == some []
#guard programOutput (body "true ? #run 4 : #run 5") == some ["literal [4]"]
#guard programOutput (body "twice(twice(3))") == some ["literal [6]", "literal [12]"]
#guard programOutput (body "#run twice(#run twice(2))") == some ["literal [4]", "literal [8]"]
#guard programOutput (source "x := #run 2; y := #run 2") == some ["literal [2]","literal [2]"]
#guard programOutput (source "x := #run missing(3)") == none
#guard output (body "#run \"abc\"") == some ["owned [97, 98, 99]"]
#guard output (source "if false { x := #run 1 } else { x := #run 2 }") == some ["literal [2]"]
#guard output (source "if flag { x := #run 1 } else { x := #run 2 }") == some ["literal [1]","literal [2]"]
#guard output (source "a :: #run []int{1,2}") == some ["ThorStageDemand.Problem.constant"]
#guard output (source "a := type_of(#run twice(3))") == some []
#guard output (body "twice(4)") debug == some ["runtime"]
#guard output (body "twice(4)") other == some ["runtime"]
#guard output (body "#run twice(4)") other == some ["ThorStageDemand.Problem.target"]
#guard output (body "#runtime #run twice(3)") == some ["ThorStageDemand.Problem.runtime"]
#guard output (body "#run foo(5)") == some ["ThorStageDemand.Problem.unresolved"]
#guard output (body "#run (4/0)") == some ["pending"]
#guard output (source "x := #run 2; y := #run 3") (fail {limit := 30,deadline := 1,elapsed := 1}) ==
  some ["ThorStageDemand.Problem.timeout"]
#guard output (body "#run 1") (fail {limit := 1,produced := 2}) == some ["ThorStageDemand.Problem.oversized"]
#guard output (body "#run 1") (fail {limit := 1,malformed := true}) == some ["ThorStageDemand.Problem.malformed"]
#guard output (body "#run 1") (fail {limit := 1,cancelled := true}) == some ["ThorStageDemand.Problem.failed"]
end HostTest
