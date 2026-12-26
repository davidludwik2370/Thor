import ThorLocalNative
import ThorFrontCache
import ThorFrontFiles
import ThorIndexCache
import ThorReuse

/- Core 8.1g. Disk hits supply syntax only. Semantic answers (including
   negative answers) are valid for a single immutable project image.
   A build always recomputes the edits, output and deferred actions. -/
namespace ThorLocalHistory
open ThorFrontGrammar ThorFrontParse ThorLocalSource ThorLocalTyping
open ThorLocalNative ThorLocalEmission
open ThorLocalAccess (Store LayoutOf Summaries Admitted)
open ThorInput (Bytes Tokens)
open ThorIndexCache (Request Fits Digest Layer ValidAction)
open ThorFrontCache (ask empty Valid Reply)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Capture the complete input to the child's semantic decisions. The parser
-- context is narrower, so a change to a dependency can still hit on disk.
structure Image where
  source : Bytes
  parser : Bytes
  files : List (Bytes × Option Bytes)
  tools : List Bytes
  target : String
  options : List String
  defines : ThorFrontFiles.Flags
  debug : Bool
  assertions : Bool
  bounds : Bool
  deriving DecidableEq

structure Key where
  skip : Nat
  specialization : Nat
  deriving DecidableEq

structure Inputs where
  selected : Bool
  path : ThorFrontFiles.Path
  ops : Operators
  accepts : Accepts
  layout : LayoutOf
  scope : Scope
  store : Store
  other : Summaries
  ctx : Context
  factories : Factories
  suffix : Bytes
  needs : List Nat

abbrev Children := Image → Key → Inputs
def enabled (w : Image) (i : Inputs) := i.selected && ThorFrontFiles.active w.defines i.path

abbrev Fragment := Option (Item × Tokens)
def parseAt (src : Bytes) (skip : Nat) : Fragment := do
  let stream ← tokensAt src skip
  let (it,tail) ← statement 1 false stream
  return (it,stream.take (stream.length-tail.length))

-- A codec may decline a record. Its only law concerns decoding its own
-- serialization at this layer, independently of any cache or resolver.
structure Codec where
  schema : Bytes
  bucket : Request → Nat
  pack : Request → Bytes
  unpack : Bytes → Nat → Option Fragment
  law : ∀ r k x, unpack (pack r) k = some x → x = parseAt r.source k

def request (c : Codec) (w : Image) : Request := ⟨c.schema,w.parser,w.source⟩

abbrev Log := List { a : ThorIndexCache.Action // ValidAction a }
def actions (xs : Log) := xs.map Subtype.val
theorem permitted (xs : Log) : ∀ a ∈ actions xs, ValidAction a := by
  intro a h
  obtain ⟨entry,_,rfl⟩ := List.mem_map.mp h
  exact entry.property

instance fit (r : Request) : Decidable (Fits r) := by unfold Fits; infer_instance

def layer (c : Codec) (r : Request) (ok : Fits r) (k : Nat) : Layer Fragment :=
  ⟨r,ok,c.bucket,c.pack,fun b => c.unpack b k⟩

def fetch (d : Digest) (c : Codec) (xs : Log) (w : Image) (k : Nat) :=
  if ok : Fits (request c w) then
    ThorIndexCache.fetch d (layer c _ ok k) (actions xs)
  else none

theorem fetchExact {d c xs w k x} (h : fetch d c xs w k = some x) :
    x = parseAt w.source k := by
  unfold fetch at h
  split at h
  · rename_i fits
    exact ThorIndexCache.fetched (l := layer c _ fits k) (permitted xs) (c.law (request c w) k) h
  · contradiction

-- The two stores can be filled, interrupted and evicted independently.
-- The most recent publication wins, including when two buckets collide.
def publish (c : Codec) (w : Image) (done : Bool) (xs : Log) : Log :=
  if h : Fits (request c w) then ⟨.publish (request c w) done,h⟩::xs else xs

theorem latest (d c xs w k) (ok : Fits (request c w)) :
    fetch d c (publish c w true xs) w k = c.unpack (c.pack (request c w)) k := by
  simp only [fetch,publish,dite_eq_left ok,ThorIndexCache.fetch,layer,actions,List.map_cons,
    ThorIndexCache.history,List.foldr_cons,ThorIndexCache.update,ThorIndexCache.probe,
    List.lookup_cons_self,Option.bind_some]
  rw [(ThorIndexCache.bound d ok ok _ (c.pack (request c w))).mpr ⟨rfl,rfl⟩]
  rfl

structure Disk where
  digest : Digest
  arena : Codec
  raw : Codec
  arenas : Log := []
  raws : Log := []
  reuse : Bool := true
  normalized : Bool := true

def readDisk (d : Disk) (w : Image) (k : Nat) : Fragment :=
  if d.reuse then
    let first := if d.normalized then fetch d.digest d.arena d.arenas w k else none
    (first <|> fetch d.digest d.raw d.raws w k).getD (parseAt w.source k)
  else parseAt w.source k

theorem diskExact (d : Disk) (w k) : readDisk d w k = parseAt w.source k := by
  have fallback : (fetch d.digest d.raw d.raws w k).getD (parseAt w.source k) =
      parseAt w.source k := by
    cases h : fetch d.digest d.raw d.raws w k with
    | none => rfl
    | some _ => exact fetchExact h
  unfold readDisk
  split
  · split
    · cases h : fetch d.digest d.arena d.arenas w k with
      | none => exact fallback
      | some _ => exact fetchExact h
    · exact fallback
  · rfl

abbrev Answer := Option (Observation × Store)
abbrev Memo := ThorFrontCache.State Key Answer
def check (i : Inputs) (frag : Fragment) : Reply Answer :=
  ⟨frag.bind fun (it,_) => ThorLocalAccess.admit i.ops i.accepts i.layout i.scope i.store i.other it,
    i.needs⟩

def oracle (child : Children) (w : Image) (k : Key) :=
  check (child w k) (parseAt w.source k.skip)

def consult (child : Children) (d : Disk) (w : Image) (k : Key) :=
  check (child w k) (readDisk d w k.skip)

theorem sameQuery (child d w) : consult child d w = oracle child w := by
  funext k
  rw [consult,diskExact,oracle]

-- Feed the cached syntax and semantic observations into the local printer.
def finish (i : Inputs) (raw : Bytes) (frag : Fragment) (v : Answer) : Option Native := do
  let (it,ts) ← frag
  let packet := parserReport i.ctx.base i.ctx.parent ts it
  let (o,batch) ← v
  let code ← rewrite ts packet.edits
  let file ← ThorInput.applyEdits raw 0 (packet.edits.map physical)
  let ids := (markers ts).map Prod.fst
  return ⟨packet,resolved i.ctx.base i.scope o,⟨code,ids,ids,file⟩,it,o,batch⟩

def fresh (i : Inputs) (raw : Bytes) (k : Nat) :=
  lower i.ops i.accepts i.layout i.scope i.store i.other raw k i.ctx

theorem finishExact (i raw k) :
    finish i raw (parseAt raw k) (check i (parseAt raw k)).value = fresh i raw k := by
  unfold finish check parseAt fresh lower
  cases h : tokensAt raw k with
  | none => rfl
  | some stream =>
    simp only [bind,Option.bind]
    cases statement 1 false stream with
    | none => rfl
    | some pair => cases pair; rfl


structure State where
  image : Image
  disk : Disk
  memo : Memo := empty false

def ValidState (child : Children) (s : State) := Valid (oracle child s.image) s.memo

-- Distinguish the absence of a selected declaration from failure to
-- translate one. Neither can be replaced by a previously successful plan.
inductive Result where
  | inactive
  | active (plan : Option Native)

def build (child : Children) (s : State) (k : Key) : Result × State :=
  let i := child s.image k
  if enabled s.image i then
    let frag := readDisk s.disk s.image k.skip
    let (v,m) := ask (consult child s.disk s.image) s.memo k
    (.active (finish i s.image.source frag v),{s with memo := m})
  else (.inactive,s)

def spec (child : Children) (w : Image) (k : Key) : Result :=
  let i := child w k
  if enabled w i then .active (fresh i w.source k.skip) else .inactive

theorem buildExact {child s} (ok : ValidState child s) (k : Key) :
    (build child s k).1 = spec child s.image k ∧
    ValidState child (build child s k).2 ∧ (build child s k).2.image = s.image := by
  obtain ⟨value,next,_⟩ := ThorFrontCache.answer ok k
  simp only [build,spec,sameQuery,diskExact]
  split
  · refine ⟨?_,next,rfl⟩
    simp only [value,oracle,finishExact]
  · exact ⟨rfl,ok,rfl⟩

theorem demands {child s k} (ok : ValidState child s)
    (on : enabled s.image (child s.image k) = true) :
    ThorFrontCache.Covers (build child s k).2.memo (child s.image k).needs := by
  simp only [build,on,ite_true,sameQuery]
  exact (ThorFrontCache.answer ok k).2.2

inductive Event where
  | compile (k : Key)
  | cutoff (k : Key) (partialAnswer : Answer) (needs : List Nat)
  | tracking (b : Bool)
  | fork (serial idle : Bool)
  | restart
  | retry
  | change (w : Image)
  | publishArena (producer : Image) (completed : Bool)
  | publishRaw (producer : Image) (completed : Bool)
  | evict (keep : Nat → Bool)
  | policy (reuse normalized : Bool)

def switchTo (s : State) (w : Image) : State :=
  ⟨w,s.disk,if s.image = w then s.memo else empty false⟩

-- Only an exportable snapshot can seed a retry. A hidden import or
-- pending demand forces discovery again.
def plans (m : Memo) : Key → Option Answer :=
  if ThorFrontMemo.run ThorFrontMemo.exportable {missed := m.dirty,demanded := !m.pending.isEmpty}
  then ThorFrontCache.lookup m else fun _ => none

theorem closedPlans {q m} (ok : Valid q m) : ThorFrontCache.Certified q (plans m) := by
  intro k v hit
  unfold plans at hit
  split at hit
  · rename_i gate
    exact ⟨m,ok,hit,gate⟩
  · contradiction

def step (child : Children) (s : State) : Event → State
  | .compile k => (build child s k).2
  | .cutoff k v ds => {s with memo := ThorFrontCache.finish s.memo k ⟨v,ds⟩ false}
  | .tracking b => {s with memo := ThorFrontCache.mode s.memo b}
  | .fork serial idle =>
    if ThorFrontMemo.run ThorFrontMemo.freeze {serial,idle,demanded := !s.memo.pending.isEmpty}
    then {s with memo := ThorFrontCache.fork s.memo}
    else {s with memo := empty false}
  | .retry => {s with memo := ThorFrontCache.retry s.memo (plans s.memo)}
  | .restart => {s with memo := empty false}
  | .change w => switchTo s w
  | .publishArena w done =>
    {s with disk.arenas := publish s.disk.arena w done s.disk.arenas}
  | .publishRaw w done =>
    {s with disk.raws := publish s.disk.raw w done s.disk.raws}
  | .evict keep =>
    let event : {a // ValidAction a} := ⟨.evict keep,True.intro⟩
    {s with disk.arenas := event::s.disk.arenas, disk.raws := event::s.disk.raws}
  | .policy b n => {s with disk.reuse := b, disk.normalized := n}

theorem switchValid {child s} (ok : ValidState child s) (w : Image) :
    ValidState child (switchTo s w) := by
  by_cases eq : s.image = w
  · subst w; simpa [switchTo] using ok
  · simp only [ValidState,switchTo,ite_eq_right eq]
    exact ThorFrontCache.initial _ _

theorem advance {child s} (ok : ValidState child s) (e : Event) :
    ValidState child (step child s e) := by
  cases e with
  | compile k => exact (buildExact ok k).2.1
  | cutoff k v ds => exact (ThorFrontCache.cutoff ok k ⟨v,ds⟩).1
  | tracking b => exact ThorFrontCache.modeValid ok b
  | fork serial idle =>
    rw [step]
    split
    · rename_i gate
      exact ThorFrontCache.forkValid ok {serial,idle} gate
    · exact ThorFrontCache.initial _ _
  | change w => exact switchValid ok w
  | retry => exact (ThorFrontCache.retained (closedPlans ok) s.memo).1
  | restart => exact ThorFrontCache.initial _ _
  | _ => exact ok

def run (child : Children) (s : State) (es : List Event) := es.foldl (step child) s

theorem invariant {child s} (ok : ValidState child s) (es : List Event) :
    ValidState child (run child s es) := by
  induction es generalizing s with
  | nil => exact ok
  | cons e _ ih => exact ih (advance ok e)

-- Trace the entire sequence, including repeat builds. The reference
-- interpreter only carries a configuration. It has no cache of either kind.
def trace (child : Children) (s : State) : List Event → List Result
  | [] => []
  | .compile k::es =>
    let (v,t) := build child s k
    v :: trace child t es
  | e::es => trace child (step child s e) es

def expected (child : Children) (w : Image) : List Event → List Result
  | [] => []
  | .compile k::es => spec child w k :: expected child w es
  | .change t::es => expected child t es
  | _::es => expected child w es

theorem traceExact {child s} (ok : ValidState child s) (es : List Event) :
    trace child s es = expected child s.image es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have next := ih (advance ok e)
    cases e with
    | compile k =>
      obtain ⟨same,_,image⟩ := buildExact ok k
      simp only [step,image] at next
      simp only [trace,expected,same,next]
    | fork serial idle =>
      simp only [trace,expected,next]
      rw [step]
      split <;> rfl
    | _ => exact next

structure History where
  initial : Image
  disk : Disk
  events : List Event

def resume (child : Children) (h : History) (w : Image) :=
  switchTo (run child ⟨h.initial,h.disk,empty false⟩ h.events) w

def after (child : Children) (h : History) (w : Image) (k : Key) :=
  (build child (resume child h w) k).1

theorem history (child) (h : History) (w k) : after child h w k = spec child w k := by
  have start : ValidState child ⟨h.initial,h.disk,empty false⟩ := ThorFrontCache.initial _ _
  exact (buildExact (switchValid (invariant start h.events) w) k).1

theorem independent (child h₁ h₂ w k) :
    after child h₁ w k = after child h₂ w k := by rw [history,history]


-- Each statement uses its own entry scope and permissions. A changed
-- source, mode or dependency may change those inputs, even on a parser hit.
theorem inactive {child w k} (off : enabled w (child w k) = false) (h) :
    after child h w k = .inactive := by simp [history,spec,off]

theorem selected {child w k i} (input : child w k = i) (on : enabled w i = true) (h) :
    after child h w k = .active (fresh i w.source k.skip) := by
  simp [history,spec,input,on]

theorem preserved {child w k i start before ts t tail it sep o batch}
    (input : child w k = i) (on : enabled w i = true)
    (atDecl : k.skip = before.length)
    (src : Source w.source start (before ++ (ts ++ t::tail)))
    (dec : Declaration {} ts it sep) (stop : Stop t)
    (ad : Admitted i.ops i.accepts i.layout i.scope i.store i.other (parts it.tree)
      (ThorLocalAccess.frozen it) o batch) (h : History) :
    ∃ p dst, after child h w k = .active (some p) ∧
      p.item = it ∧ p.obs = o ∧ p.batch = batch ∧
      Correct w.source ts i.ops i.accepts i.layout i.scope i.store i.other i.ctx p ∧
      Preservation w.source ts it p.output dst ((markers ts).map Prod.fst) i.ops i.accepts i.scope o := by
  obtain ⟨p,made,item,obs,b,ok⟩ := produced src dec stop ad i.ctx
  obtain ⟨dst,pr⟩ := ok.preserved
  rw [item,obs] at pr
  exact ⟨p,dst,by rw [selected input on,atDecl,fresh,made],item,obs,b,ok,pr⟩

theorem rejected {child w k i start before ts t tail it sep}
    (input : child w k = i) (on : enabled w i = true)
    (atDecl : k.skip = before.length)
    (src : Source w.source start (before ++ (ts ++ t::tail)))
    (dec : Declaration {} ts it sep) (stop : Stop t)
    (bad : ∀ o batch, ¬ Admitted i.ops i.accepts i.layout i.scope i.store i.other
      (parts it.tree) (ThorLocalAccess.frozen it) o batch) (h : History) :
    after child h w k = .active none := by
  rw [selected input on,atDecl,fresh,invalid src dec stop bad]

def validate (child : Children) (h : History) (w : Image) (k : Key) (actual : Evidence) :=
  let i := child w k
  match after child h w k with
  | .active (some p) =>
    (reread p.output k.skip).isSome && decide (report i.scope i.factories i.ctx i.suffix p = actual)
  | _ => false

theorem validateExact {child w k i} (input : child w k = i) (h actual) :
    validate child h w k actual =
      (enabled w i && replay i.ops i.accepts i.layout i.scope i.store i.other w.source
        k.skip i.ctx i.factories i.suffix actual) := by
  simp only [validate,history,spec,input,fresh,replay]
  cases enabled w i <;> cases lower i.ops i.accepts i.layout i.scope i.store i.other
    w.source k.skip i.ctx <;> rfl

theorem changed {child h w k actual other}
    (ok : validate child h w k actual = true) (diff : other ≠ actual) (later) :
    validate child later w k other = false := by
  rw [validateExact rfl,Bool.and_eq_true] at ok
  rw [validateExact rfl,ThorLocalNative.unique ok.2 diff,Bool.and_false]

theorem checked {child w k i start before ts t tail it sep h actual}
    (input : child w k = i) (atDecl : k.skip = before.length)
    (src : Source w.source start (before ++ (ts ++ t::tail)))
    (dec : Declaration {} ts it sep) (stop : Stop t)
    (ok : validate child h w k actual = true) :
    enabled w i = true ∧ ∃ p dst xs u rest,
      after child h w k = .active (some p) ∧ p.item = it ∧
      Correct w.source ts i.ops i.accepts i.layout i.scope i.store i.other i.ctx p ∧
      report i.scope i.factories i.ctx i.suffix p = actual ∧
      Preservation w.source ts it p.output dst ((markers ts).map Prod.fst) i.ops i.accepts i.scope p.obs ∧
      reread p.output before.length = some (xs,u,rest) ∧
      (∀ n flag, target xs u rest n flag = some (dst,u::rest)) := by
  rw [validateExact input,Bool.and_eq_true,atDecl] at ok
  obtain ⟨p,dst,xs,u,rest,made,more⟩ := ThorLocalNative.sound src dec stop ok.2
  rw [selected input ok.1,atDecl,fresh,made]
  exact ⟨ok.1,p,dst,xs,u,rest,rfl,more⟩

-- A child may depend on any number of compile-time requests, including
-- requests whose answers change the type, shape or availability of an
-- initializer. Their packet histories are independent of syntax storage.
abbrev Jobs := Image → Key → List ThorReuse.Inputs
abbrev Records := Image → Key → ThorReuse.Inputs → Option ThorReuse.Record
abbrev Interpret := Image → Key → List ThorFresh.Result → Inputs

def withRecords (jobs : Jobs) (eval : Interpret) (rs : Records) : Children := fun w k =>
  eval w k ((jobs w k).map fun j => ThorReuse.use j (rs w k j))

def withoutRecords (jobs : Jobs) (eval : Interpret) : Children := fun w k =>
  eval w k ((jobs w k).map ThorReuse.fresh)

theorem current (jobs eval rs) : withRecords jobs eval rs = withoutRecords jobs eval := by
  funext w k
  simp only [withRecords,withoutRecords,ThorReuse.warm]

theorem allBuilds (jobs eval rs w d es) :
    trace (withRecords jobs eval rs) ⟨w,d,empty false⟩ es =
      expected (withoutRecords jobs eval) w es := by
  rw [current]
  exact traceExact (s := ⟨w,d,empty false⟩) (child := withoutRecords jobs eval)
    (ThorFrontCache.initial _ _) es

-- Packet availability can change even between two visits to the same
-- declaration. Keep the semantic memo alive across those visits.
def playback (jobs : Jobs) (eval : Interpret) (s : State) :
    List (Event × Records) → List Result
  | [] => []
  | (e,rs)::es =>
    let child := withRecords jobs eval rs
    let rest := playback jobs eval (step child s e) es
    match e with
    | .compile k => (build child s k).1 :: rest
    | _ => rest

theorem arbitraryRecords (jobs eval s es) :
    playback jobs eval s es = trace (withoutRecords jobs eval) s (es.map Prod.fst) := by
  induction es generalizing s with
  | nil => rfl
  | cons head es ih =>
    obtain ⟨e,rs⟩ := head
    simp only [playback,current,ih,List.map_cons]
    cases e <;> rfl

theorem composition (jobs eval w d es) :
    playback jobs eval ⟨w,d,empty false⟩ es =
      expected (withoutRecords jobs eval) w (es.map Prod.fst) := by
  rw [arbitraryRecords]
  exact traceExact (s := ⟨w,d,empty false⟩) (child := withoutRecords jobs eval)
    (ThorFrontCache.initial _ _) _


end ThorLocalHistory
