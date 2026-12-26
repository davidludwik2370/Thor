import ThorParsedTotal

/- B13 consumers must extract the guarantees from composition itself.
   They cannot restart the proof from a caller-supplied graph or job list. -/
namespace PostCheck
open ThorParsedDelivery
open ThorParsedTotal
open ThorParsedHost (cold)
open ThorFrontDiscovery (Image)
open ThorInput (word)
set_option maxRecDepth 20000
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 2400

theorem oneSession {r img h m} (ok : dispatch r img h = .delivered m) :
    ∃ s, prepare r img h = some s ∧ Selected r img s ∧ Reviewed r img s ∧ Staged r s h ∧
      ThorParsedPublication.emit s = some m := by
  have result := composition (.package r img h)
  simp only [Claim,ok,outcome] at result
  obtain ⟨s,run,_,_,_,g,p,t,delivered,_⟩ := result.2.2.1
  exact ⟨s,run,g,p,t,delivered⟩

theorem baseGraph {r img h m} (ok : dispatch r img h = .delivered m) :
    ∃ s w fs es, prepare r img h = some s ∧ ThorParsedPublication.emit s = some m ∧
      ThorParsedTargets.derive img r.root r.flags r.fuel r.limit = some (w,fs,es) ∧
      es <+: s.entries ∧ (∀ k, k ∈ es.map Prod.fst ↔ ThorFrontBodies.Reached w k) := by
  obtain ⟨s,run,graph,_,_,delivery⟩ := oneSession ok
  obtain ⟨w,fs,es,base,_,initial,_,exactKeys,_⟩ := graph
  exact ⟨s,w,fs,es,run,delivery,base,initial,exactKeys⟩

theorem receiptSites {r img h m} (ok : dispatch r img h = .delivered m) :
    ∃ s jobs, prepare r img h = some s ∧ ThorParsedPublication.emit s = some m ∧
      ThorParsedDemand.build s.world.catalog s.project r.options s.entries = some jobs ∧
      (ThorStagePlan.demand jobs).map (·.facts.site) =
        (ThorParsedHost.execute s.world.catalog s.project r.options h jobs).map Prod.fst := by
  obtain ⟨s,run,_,_,stage,delivery⟩ := oneSession ok
  obtain ⟨jobs,_,built,_,_,_,sites,_⟩ := stage
  exact ⟨s,jobs,run,delivery,built,sites⟩

theorem noSilentApproval {r img h m}
    (missing : ThorParsedReview.report img r.root r.flags ≠ some .allow) :
    dispatch r img h ≠ .delivered m := by
  intro ok
  obtain ⟨_,_,_,permission,_⟩ := oneSession ok
  exact missing permission.1

theorem recoveredMap {src i bs workers xs}
    (issued : ThorParsedPayload.publish src i = some bs)
    (map : ThorParsedPayload.decode bs = some (.map workers xs)) :
    ∀ r n log, ThorHelperWorkers.dispatch (ThorParsedLibrary.request r xs.length workers) = some n →
      ThorSchedule.Run (ThorHelperWorkers.bank (ThorParsedLibrary.request r xs.length workers) n) log →
      ThorHelperWorkers.collect xs.length (fun i => ThorParsedLibrary.item (xs[i]?.getD 0)) log =
        xs.map (some ∘ ThorParsedLibrary.item) := by
  have proof := composition (.helper src i)
  simp only [Claim,issued,Payload.outcome] at proof
  exact proof.2.1 workers xs map

#print axioms ThorParsedTotal.composition
#print axioms oneSession
#print axioms baseGraph
#print axioms receiptSites
#print axioms noSilentApproval
#print axioms recoveredMap

def settings : ThorParsedJobs.Settings := ⟨⟨.normal,false,[1],[1],[],[],2⟩,{},[],{limit := 2048}⟩
def req : Request := ⟨"in",[],96,96,settings,"main"⟩
def project (s : String) : Image :=
  {disk := [⟨"in","main.thor",word ("package main\n" ++ s)⟩], system := "darwin", arch := "arm64"}

def delivered (s : String) :=
  match dispatch req (project s) cold with
  | .delivered _ => true
  | _ => false

def rejected (s : String) :=
  match dispatch req (project s) cold with
  | .reject _ => true
  | _ => false

def mapSource := "import b \"thor:basic\"\ntwice :: proc(x:int)->int{return x+x}\nmain ::proc(){x:=b.pmap([]int{1,2},twice,workers=2)}"
def helper (s : String) (i : Nat) := (ThorParsedPayload.publish (word ("package main\n" ++ s)) i).isSome
def fmt := "main :: proc(){x := f\"{42:04d}\"}"
def build := "main :: proc(){x := [x+1 for x in 0..<3 if x>0]}"

-- A decoded packet is not the containing package. Keep the exact
-- operation and occurrence independent of the package loader.
#guard helper fmt 9 && !helper fmt 8 && !delivered fmt
#guard helper build 9 && !helper build 8 && !delivered build
#guard helper mapSource 26 && !helper mapSource 27 && !delivered mapSource

-- Changing the entry body can leave a valid graph but no shared Odin
-- syntax. No readback means no delivery, even on a cold success upstream.
def index (i : String) := "main :: proc(){ a:=[2]int{1,2};i:=1;x:=a[" ++ i ++ "] }"
#guard delivered (index "1")
#guard !delivered (index "-1") && !rejected (index "-1")
#guard !delivered (index "i") && !rejected (index "i")
#guard !delivered "main :: proc(){x:=2; switch x {case <3:x=1;case:x=0}}"
#guard !delivered "main :: proc(){x:=2**3}"
#guard delivered "main :: proc(){x:>2;a:=[2]int{x,0};a[1]=x}"
#guard rejected "main :: proc(){x:>2;a:=[2]int{x,0};a[1],x=x,0}"
#guard rejected "main :: proc(){x:>2;a:=[2]int{x,0};x,a[1]=0,x}"
#guard rejected "main :: proc(){x:> []int{1,2};a:=x[:];a[1]=0}"
#guard delivered "id ::proc(x:int,y:int=1)->int{return x+y}\nmain :: proc(){a:>id(3)}"
#guard delivered "twice ::proc(x:$T)->T{return x+x}\nmain :: proc(){a:>twice(3)}"
#guard !delivered "main :: proc(){a:>missing(3)}"

end PostCheck
