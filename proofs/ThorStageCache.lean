import ThorStageExecute

/- A population of committed typed results and a separately fallible
   transport. Only a miss calls the producer. Origin is established by
   publication from the empty state, never by re-evaluating a hit. -/
namespace ThorStageCache
open ThorStageDemand (Facts Options)
open ThorStageExecute (Answer)
open ThorStageSnapshot (Frozen)
open ThorInput (Bytes)
open ThorReuse (Env Unit Files)
set_option maxHeartbeats 4000000

-- Semantic identity includes the requested declaration, specialized ABI,
-- values (including captured data), source selection and file policies.
-- Absence and an empty file are different resource observations.
structure Key where
  env : Env
  facts : Facts
  callee : ThorTyped.Key
  profile : ThorInvokePlan.Profile
  arguments : ThorExpressions.Pack
  captures : List Bytes
  root : Bytes
  units : List ThorReuse.Unit
  files : Files
  regions : List (Bytes × ThorTyped.Config)
  deriving DecidableEq

def Key.options (k : Key) : Options := ⟨k.env.mode,k.env.debug,k.env.host == k.env.target⟩

def complete (k : Key) :=
  let paths := k.units.map ThorReuse.Unit.path
  let inputs := k.files.map Prod.fst
  k.options.host && paths.contains k.root &&
  decide paths.Nodup && decide inputs.Nodup &&
  k.units.all (fun u => u.imports.all paths.contains && u.resources.all inputs.contains) &&
  k.profile.pureFn == k.facts.pureFn &&
  let labels := k.regions.map Prod.fst
  decide labels.Nodup && paths.all labels.contains && labels.all paths.contains

inductive Uses (k : Key) : Bytes → Prop where
  | root : Uses k k.root
  | follow {u v} : Uses k u.path → u ∈ k.units → v ∈ u.imports → Uses k v

theorem dependencies {k path} (covered : complete k) (h : Uses k path) :
    (∃ cfg, (path,cfg) ∈ k.regions) ∧
    (∃ u ∈ k.units, u.path = path ∧ ∀ r ∈ u.resources, ∃ data, (r,data) ∈ k.files) := by
  simp only [complete,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at covered
  obtain ⟨covered,⟨_,policies⟩,_⟩ := covered
  have inside : path ∈ k.units.map ThorReuse.Unit.path := by
    induction h with
    | root => exact covered.1.1.1.1.2
    | follow _ mem edge _ => exact (covered.1.2 _ mem).1 _ edge
  obtain ⟨⟨_,cfg⟩,record,rfl⟩ := List.mem_map.mp (policies path inside)
  refine ⟨⟨cfg,record⟩,?_⟩
  obtain ⟨u,mem,eq⟩ := List.mem_map.mp inside
  refine ⟨u,mem,eq,?_⟩
  intro r mr
  obtain ⟨⟨_,data⟩,found,rfl⟩ := List.mem_map.mp ((covered.1.2 u mem).2 r mr)
  exact ⟨data,found⟩

-- The schema and exact payload belong to the packet, not to the key.
-- The model uses typed tokens. Physical encodings and digest equality
-- must refine this comparison before an implementation can use it.
structure Packet where
  key : Key
  value : Frozen
  deriving DecidableEq

abbrev Store := List Packet
abbrev Meaning := Key → Answer
def Sound (f : Meaning) (db : Store) := ∀ p ∈ db, f p.key = some (.ok p.value)

def acceptable (k : Key) (v : Frozen) :=
  complete k && v.valid && (k.profile.results.head? == some v.ty) &&
    ThorStageSnapshot.family v.shape == k.facts.family

-- The index can yield a missing, truncated, changed or stale entry.
-- Acceptance requires exact correspondence with a committed record.
def lookup (db : Store) (k : Key) (candidate : Option Packet) : Option Frozen := do
  let p ← candidate
  if k = p.key ∧ acceptable k p.value ∧ p ∈ db then some p.value else none

theorem hit {db k candidate v} : lookup db k candidate = some v ↔
    candidate = some ⟨k,v⟩ ∧ acceptable k v ∧ (⟨k,v⟩ : Packet) ∈ db := by
  rcases candidate with (_|⟨key,w⟩)
  · simp [lookup]
  · simp [lookup,Packet.mk.injEq]; grind

theorem invalidated {db k p} (changed : p.key ≠ k ∨ p ∉ db ∨ ¬acceptable k p.value) :
    lookup db k (some p) = none := by
  cases got : lookup db k (some p) with
  | none => rfl
  | some v => obtain ⟨h,a,m⟩ := hit.mp got; cases Option.some.inj h; grind

theorem origin {f db k p v} (inv : Sound f db) (got : lookup db k p = some v) :
    f k = some (.ok v) := inv _ (hit.mp got).2.2

def publish (db : Store) (k : Key) : Answer → Store
  | some (.ok v) => if acceptable k v then ⟨k,v⟩::db else db
  | _ => db

theorem committed {f db k v} (inv : Sound f db) (run : f k = some (.ok v)) :
    Sound f (publish db k (some (.ok v))) := by
  simp only [publish]
  split
  · intro p m
    rcases List.mem_cons.mp m with rfl | h
    · exact run
    · exact inv p h
  · exact inv

theorem failure (db k why) : publish db k (some (.error why)) = db ∧
    publish db k none = db := ⟨rfl,rfl⟩

theorem warm {k v} (db) (ok : acceptable k v) :
    lookup (publish db k (some (.ok v))) k (some ⟨k,v⟩) = some v := by
  simp [hit,publish,ok]

def fetch (db : Store) (k : Key) (p : Option Packet) (compute : _root_.Unit → Answer) : Answer :=
  match lookup db k p with
  | some v => some (.ok v)
  | none => compute ()

theorem avoids {db k p v} (ok : lookup db k p = some v) (compute) :
    fetch db k p compute = some (.ok v) := by simp [fetch,ok]

theorem reuse {f db} (inv : Sound f db) (k p) {compute} (cold : compute () = f k) :
    fetch db k p compute = f k := by
  cases e : lookup db k p with
  | some v => rw [avoids e,origin inv e]
  | none => simp [fetch,e,cold]

structure Read where
  key : Key
  candidate : Option Packet
  enabled : Bool
  keep : Bool

-- Multi-site replay with arbitrary delivery, bypass and eviction. Model
-- interrupted publication as a miss or no commit, never a partial value.
def session (f : Meaning) (db : Store) : List Read → List Answer
  | [] => []
  | r::rs =>
    let p := if r.enabled then r.candidate else none
    let a := fetch db r.key p (fun _ => f r.key)
    let next := if r.keep then (if r.enabled then publish db r.key a else db) else []
    a :: session f next rs

theorem empty (f) : Sound f [] := by simp [Sound]

theorem recording {f db} (inv : Sound f db) (k) : Sound f (publish db k (f k)) := by
  rcases t : f k with (_|err|v)
  · exact inv
  · exact inv
  · exact committed inv t

theorem replay {f db} (inv : Sound f db) (rs : List Read) :
    session f db rs = rs.map (fun r => f r.key) := by
  induction rs generalizing db with
  | nil => rfl
  | cons r rs ih =>
    simp only [session,reuse inv _ _ (compute := fun _ => f r.key) rfl,List.map_cons]
    congr 1
    apply ih
    split
    · split
      · exact recording inv _
      · exact inv
    · exact empty _

end ThorStageCache
