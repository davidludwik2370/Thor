import ThorIndexDispatch
import ThorIndexCache
import ThorIndexArena

/- Parser caches, role resolution and the ordered dispatch, followed by
   the decoded renderer and target interpreter. At the raw protocol edge
   the cache stores the very bytes read on a miss. At the normalized edge
   two different codecs are involved, so the round trip matters. -/
namespace ThorIndexProduction
open ThorInput ThorIndexRoute ThorIndexFrontend ThorIndexRows ThorIndexDispatch
open ThorIndexSource ThorIndexDelivery ThorIndexOdin ThorIndex
open ThorIndexBytes (Example raw term returned)
open ThorIndexCache (Request Action Digest Fits ValidAction probe history)
open ThorEvaluation (Calls)

structure Store where
  digest : Digest
  bucket : Request → Nat
  actions : List Action
  valid : ∀ a ∈ actions, ValidAction a

-- A process may disable either cache. Only representable requests get a
-- record. A decoder miss takes the same fallback as a physical miss.
def lookupBytes (store : Store) (enabled : Bool) (make : Request → Bytes)
    (r : Request) : Option Bytes :=
  if enabled && decide (r.schema.length < 256^8 ∧ r.context.length < 256^8 ∧
                         r.source.length < 256^8) then
    probe store.digest store.bucket (history store.digest store.bucket make store.actions) r
  else none

theorem from_writer {store flag make r bs} (h : lookupBytes store flag make r = some bs) :
    bs = make r := by
  unfold lookupBytes at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ThorIndexCache.hit _ _ _ store.valid ok.2 h
  · contradiction

def rawRead (store : Store) (enabled : Bool) (make : Request → Bytes)
    (decode : Bytes → Option Wire) (r : Request) :=
  ((lookupBytes store enabled make r).bind decode).orElse fun _ => decode (make r)

-- No inverse assumption for the JSON library. A hit and the cold path
-- apply the very same decoder to the same frontend stdout.
theorem same_stdout (store enabled make decode) :
    rawRead store enabled make decode = fun r => decode (make r) := by
  funext r
  unfold rawRead
  cases h : lookupBytes store enabled make r with
  | none => rfl
  | some bytes =>
    rw [from_writer h,Option.bind]
    cases decode (make r) <;> rfl

structure Options where
  enabled : Bool
  normalized : Bool
  arena : Store
  schema : Bytes
  context : Bytes

def request (cfg : Options) (src : Bytes) : Request :=
  ⟨cfg.schema,cfg.context,src⟩

-- The serializer projects the node table. The framing lemma also holds
-- for a full payload including the untouched suffix.
def table (parser : Bytes → Option Wire) (r : Request) :=
  ((parser r.source).map ThorIndexArena.write).getD []

open ThorIndexArena (Cached snapshot)

def nodes (cfg : Options) (parser : Bytes → Option Wire) (src : Bytes) :=
  let candidate := lookupBytes cfg.arena (cfg.enabled && cfg.normalized)
    (table parser) (request cfg src)
  (candidate.bind ThorIndexArena.read).orElse fun _ => (parser src).map snapshot

theorem unchanged {parser src w} (cfg : Options)
    (wire : parser src = some w)
    (restored : ThorIndexArena.read (ThorIndexArena.write w) = some (snapshot w)) :
    nodes cfg parser src = some (snapshot w) := by
  unfold nodes
  cases h : lookupBytes cfg.arena _ _ _ with
  | none => simp [wire]
  | some data =>
    rw [from_writer h,table,request]
    simp [wire,restored]

-- No cold-parser lookup on a hit. Resolve the declared type, bound,
-- return arity and saving decision using just the restored table.
def issue (src : Bytes) (ns : List Cached) : Option Site := do
  let w := ns.map fun n => Row.mk n.kind n.pos n.parent n.ident n.op 0 ⟨n.roles,[]⟩
  guard (w.zipIdx.all fun (n,i) => rowOK src n i)
  let ls := ns.map Cached.links
  let p ← unpack w ls
  let c ← context src w ls p
  -- Use only the role-derived packet. The independent token projection
  -- is a comparison in the proof, never an oracle for this execution.
  choose c (route src p)

theorem issued {src ns site} (ok : issue src ns = some site) :
    ∃ p, route src p = some site := by
  obtain ⟨_,_,valid⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,_,rest⟩ := Option.bind_eq_some_iff.mp valid
  obtain ⟨c,_,chosen⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨p,(reaches.mp chosen).2.2.2.2⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem both (e : Example) :
    issue (raw e) (snapshot (rows e)) = dispatch (raw e) (rows e) (packet e) := by
  cases e <;> decide +kernel

def produce (cfg : Options) (parser : Bytes → Option Wire) (src : Bytes)
    (salt path : String) : Option Bytes := do
  let ns ← nodes cfg parser src
  let site ← issue src ns
  lower src site salt path

def throughRaw (cfg : Options) (store : Store) (make : Request → Bytes)
    (decode : Bytes → Option Wire) (src : Bytes) (salt path : String) :=
  produce cfg (fun bytes => rawRead store cfg.enabled make decode
    ⟨word "odin-frontend-raw-v2",cfg.context,bytes⟩) src salt path

theorem raw_erasure (cfg store make decode src salt path) :
    throughRaw cfg store make decode src salt path =
      produce cfg (fun bytes => decode (make
        ⟨word "odin-frontend-raw-v2",cfg.context,bytes⟩)) src salt path := by
  rw [throughRaw,same_stdout]

theorem output {parser src w s} (cfg : Options) (salt path : String)
    (wire : parser src = some w)
    (restored : ThorIndexArena.read (ThorIndexArena.write w) = some (snapshot w))
    (route : issue src (snapshot w) = some s) :
    produce cfg parser src salt path = some (layout src s salt path) := by
  rw [produce,unchanged cfg wire restored]
  simp only [bind,Option.bind,route]
  exact lower_total ..

theorem arena_agrees (e : Example) :
    ThorIndexArena.read (table buildRows (request cfg (raw e))) =
      some (ThorIndexArena.snapshot (rows e)) := by
  rw [table,request,recognized]
  exact ThorIndexArena.roundtrip e

-- No acceptance, successful parse, resulting bytes, lookup outcome or
-- chosen slot is an input to this theorem.
theorem closed (cfg : Options) (e : Example) (salt path : String)
    (f : Calls) (k : Int → Work α) :
    ∃ out t, produce cfg buildRows (raw e) salt path = some out ∧
      out = ThorIndexBytes.output e salt path ∧
      compileFile (raw e) salt path = some out ∧
      returned (raw e) = some t ∧ TypedResult (raw e) t ∧
      readFile (raw e) (expected e) salt path out = some t ∧
      after (execute f t) k = after (lift (ThorEvaluation.evaluate .checked f t)) k := by
  refine ⟨layout (raw e) (expected e) salt path,term e,?_,same_image ..,total ..,
    (examples e).result,typed (examples e).result,reread ..,?_⟩
  · exact output cfg salt path (recognized e) (ThorIndexArena.roundtrip e) ((both e).trans (enters e))
  · rw [semantics]

-- The only frontend premise concerns a cold parse of this file. No
-- assumption about another input, either cache's contents, the dispatch
-- choice, the output, or a successful run of the validator is required.
theorem refinement (cfg : Options) (store : Store) (make : Request → Bytes)
    (decode : Bytes → Option Wire) (e : Example) (salt path : String)
    (cold : decode (make ⟨word "odin-frontend-raw-v2",cfg.context,raw e⟩) =
      buildRows (raw e)) :
    throughRaw cfg store make decode (raw e) salt path =
      produce cfg buildRows (raw e) salt path := by
  rw [raw_erasure]
  have uniform := (both e).trans (enters e)
  exact (output (src := raw e) (parser := fun bytes =>
    decode (make ⟨word "odin-frontend-raw-v2",cfg.context,bytes⟩))
    cfg salt path (cold.trans (recognized e))
    (ThorIndexArena.roundtrip e) uniform).trans
    (output cfg salt path (recognized e) (ThorIndexArena.roundtrip e) uniform).symm

-- At the process boundary one equality about a cold invocation suffices
-- for both cache layers and every subsequent history in these stores.
theorem composed (cfg : Options) (store : Store) (make : Request → Bytes)
    (decode : Bytes → Option Wire) (e : Example) (salt path : String)
    (f : Calls) (k : Int → Work α)
    (cold : decode (make ⟨word "odin-frontend-raw-v2",cfg.context,raw e⟩) =
      buildRows (raw e)) :
    ∃ out t, throughRaw cfg store make decode (raw e) salt path = some out ∧
      out = ThorIndexBytes.output e salt path ∧
      compileFile (raw e) salt path = some out ∧
      returned (raw e) = some t ∧ TypedResult (raw e) t ∧
      readFile (raw e) (expected e) salt path out = some t ∧
      after (execute f t) k = after (lift (ThorEvaluation.evaluate .checked f t)) k := by
  rw [refinement cfg store make decode e salt path cold]
  exact closed cfg e salt path f k

end ThorIndexProduction
