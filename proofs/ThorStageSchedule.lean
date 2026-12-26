import ThorStagePlan
import ThorStageCache

/- Selection, specialization and replay compose before materialization.
   Request witnesses (including nested arguments) are visited regardless
   of the outer cache hit. Failed or unfinished prefixes have no suffix. -/
namespace ThorStageSchedule
open ThorStageDemand (Decision Problem)
open ThorStagePlan (Job Plan demand discover)
open ThorStageExecute (Result Answer choose stage publish)
open ThorStageCache (Key Store Packet Meaning Sound fetch reuse recording)
open ThorStageSnapshot (Frozen)
set_option maxHeartbeats 2400000

abbrev Task := Job Key
def key (j : Task) := {j.arg with facts := j.facts}
abbrev Ready := Key → Bool
abbrev Index := Key → Option Packet

def step (f : Meaning) (ready : Ready) (j : Task) :=
  stage (key j).options j.facts (ready (key j)) (fun _ => f (key j))

def proceed : Result → Bool
  | .residual | .ready _ => true
  | _ => false

def record (j : Task) (r : Result) := (j.facts.site,r)
abbrev Stream := List (ThorTyped.Site × Result)

def spec (f : Meaning) (ready : Ready) : List Task → Stream
  | [] => []
  | j::js =>
    let r := step f ready j
    record j r :: (if proceed r then spec f ready js else [])

-- Leave the helper thunk untouched on a hit, refusal, or runtime call.
-- Store only successes that also satisfy the binding's context.
def dispatch (produce : Meaning) (ready : Ready) (enabled : Bool)
    (index : Index) (db : Store) (j : Task) : Result × Store :=
  let k := key j
  match choose k.options j.facts (ready k) with
  | .deferCall => (.residual,db)
  | .refuse why => (.error j.facts.site why,db)
  | .start =>
    let value := if enabled then fetch db k (index k) (fun _ => produce k) else produce k
    let r := publish j.facts value
    match r with
    | .ready _ => (r,if enabled then ThorStageCache.publish db k value else db)
    | _ => (r,db)

theorem correct {f db} (inv : Sound f db) (ready enabled index j) :
    let x := dispatch f ready enabled index db j
    x.1 = step f ready j ∧ Sound f x.2 := by
  have hit := reuse inv (key j) (index (key j)) (compute := fun _ => f (key j)) rfl
  simp only [dispatch,hit,ite_self,step,stage]
  cases choose (key j).options j.facts (ready (key j)) with
  | deferCall | refuse => exact ⟨rfl,inv⟩
  | start =>
    cases publish j.facts (f (key j)) <;> cases enabled <;>
      first | exact ⟨rfl,inv⟩ | exact ⟨rfl,recording inv _⟩

def schedule (f : Meaning) (ready : Ready) (enabled : Bool) (index : Index) :
    Store → List Task → Stream
  | _,[] => []
  | db,j::js =>
    let (r,next) := dispatch f ready enabled index db j
    record j r :: (if proceed r then schedule f ready enabled index next js else [])

theorem prefixAgreement {f db} (inv : Sound f db) (ready enabled index js) :
    schedule f ready enabled index db js = spec f ready js := by
  induction js generalizing db with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨eq,next⟩ := correct inv ready enabled index j
    simp only [schedule,spec,eq,ih next]

theorem replay {f db} (inv : Sound f db) (ready enabled index) (p : Plan Key) :
    schedule f ready enabled index db (discover p false []) = spec f ready (demand p) := by
  rw [ThorStagePlan.once,prefixAgreement inv]

theorem first {f db} (inv : Sound f db) (ready enabled index j js)
    (e : Problem) (bad : step f ready j = .error j.facts.site e) :
    schedule f ready enabled index db (j::js) = [(j.facts.site,.error j.facts.site e)] := by
  simp [prefixAgreement inv,spec,bad,record,proceed]

theorem success {f db} (inv : Sound f db) (ready enabled index) (p : Plan Key)
    (ok : ∀ j ∈ demand p, proceed (step f ready j)) :
    schedule f ready enabled index db (discover p false []) =
      (demand p).map (fun j => record j (step f ready j)) := by
  rw [replay inv]
  generalize demand p = js at *
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.forall_mem_cons] at ok
    simp [spec,ok.1,ih ok.2]

-- No permutation or omission of a batched result is permitted. Bind
-- each item to its source position and specialization before publishing.
def batch (jobs : List Key) (rows : List Packet) :=
  rows.map Packet.key == jobs && rows.all (fun p => ThorStageCache.acceptable p.key p.value)

theorem positions {jobs rows} (valid : batch jobs rows) :
    rows.length = jobs.length ∧
    ∀ (i : Nat) (p : Packet), rows[i]? = some p → jobs[i]? = some p.key ∧ ThorStageCache.acceptable p.key p.value := by
  simp [batch,List.all_eq_true] at valid
  obtain ⟨rfl,h⟩ := valid
  refine ⟨by simp,fun i p got => ⟨by simp [got],h p (List.mem_of_getElem? got)⟩⟩

end ThorStageSchedule
