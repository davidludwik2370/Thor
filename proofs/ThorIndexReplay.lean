import ThorIndexPublish

/- Object order can vary from one frontend process to another. Do not
   require the raw cache to contain the same byte string as a fresh call.
   Admit independently replayed responses at each completed publication.
   The only response contracts needed are for the particular request. -/
namespace ThorIndexReplay
open ThorInput ThorIndexCache ThorIndexExternal ThorIndexSource
open ThorIndexBytes (Example raw)
open ThorIndexProduction (Options nodes unchanged)
open ThorIndexProtocol (decode)

def Matches (r : Request) (bs : Bytes) :=
  ThorIndexProtocol.read bs = frontend r.source

-- Model just the completed records. Failed writes leave the history as
-- it was, and evictions can keep any subset of the completed records.
inductive Records (d : Digest) (bucket : Request → Nat) (focus : Request) : Store → Prop
  | empty : Records d bucket focus []
  | put {rest} (prior : Records d bucket focus rest) (r : Request) (data : Bytes)
        (fits : Fits r) (checked : r = focus → Matches r data) :
      Records d bucket focus ((bucket r,encode d r data)::rest)
  | evict {rest} (prior : Records d bucket focus rest) (keep : Nat → Bool) :
      Records d bucket focus (rest.filter (fun row => keep row.1))

theorem provenance {d bucket q cache} (h : Records d bucket q cache)
    {row} (mem : row ∈ cache) :
    ∃ r bs, Fits r ∧ row.2 = encode d r bs ∧ (r = q → Matches r bs) := by
  induction h with
  | empty => contradiction
  | put prior r data fits checked ih =>
    rcases List.mem_cons.mp mem with same | earlier
    · subst row; exact ⟨r,data,fits,rfl,checked⟩
    · exact ih earlier
  | evict _ _ ih => exact ih (List.mem_filter.mp mem).1

theorem replay_hit {d bucket q cache} (h : Records d bucket q cache) (fits : Fits q)
    {bs} (hit : probe d bucket cache q = some bs) : Matches q bs := by
  obtain ⟨record,found,ok⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,data,size,origin,checked⟩ := provenance h (member found)
  change record = _ at origin
  rw [origin] at ok
  obtain ⟨rfl,rfl⟩ := (bound d fits size data bs).mp ok
  exact checked rfl

structure Source where
  digest : Digest
  bucket : Request → Nat
  cache : Store
  miss : Request → Bytes

def reply (s : Source) (enabled : Bool) (r : Request) : Bytes :=
  if enabled && decide (r.schema.length < 256^8 ∧ r.context.length < 256^8 ∧
                        r.source.length < 256^8) then
    (probe s.digest s.bucket s.cache r).getD (s.miss r)
  else s.miss r

theorem replay {s : Source} {r : Request} (enabled)
    (good : Records s.digest s.bucket r s.cache) (cold : Matches r (s.miss r)) :
    Matches r (reply s enabled r) := by
  unfold reply
  split
  · rename_i fits
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
    cases h : probe s.digest s.bucket s.cache r with
    | none => exact cold
    | some bs => exact replay_hit good fits.2 h
  · exact cold

def request (cfg : Options) (src : Bytes) : Request :=
  ⟨word "odin-frontend-raw-v2",cfg.context,src⟩

def parse (cfg : Options) (s : Source) (src : Bytes) :=
  decode (reply s cfg.enabled (request cfg src))

def execute (cfg : Options) (s : Source) (src : Bytes) (salt path : String) :
    Option Bytes := do
  let ns ← nodes cfg (parse cfg s) src
  let p ← (ThorIndexResolve.resolveIndex src ns).map ThorIndexState.plan
  let state ← ThorIndexState.close src p (prefixOf salt) path ThorIndexState.empty
  ThorIndexState.assembleFile src p (prefixOf salt) state

theorem same (cfg : Options) (s : Source) (e : Example) (salt path : String)
    (good : Records s.digest s.bucket (request cfg (raw e)) s.cache)
    (cold : Matches (request cfg (raw e)) (s.miss (request cfg (raw e)))) :
    execute cfg s (raw e) salt path =
      ThorIndexState.compile cfg cfg.arena (raw e) salt path := by
  have ok := replay cfg.enabled good cold
  have exactRows : parse cfg s (raw e) = some (ThorIndexRows.rows e) := by
    unfold Matches at ok
    rw [parse,decode,ok]
    exact agreement e
  rw [execute,ThorIndexState.compile,unchanged cfg exactRows (ThorIndexArena.roundtrip e),
      ThorIndexProtocol.restored]

open ThorIndexPublish

theorem retry (cfg : Options) (s : Source) (e : Example) (salt path : String)
    (good : Records s.digest s.bucket (request cfg (raw e)) s.cache)
    (cold : Matches (request cfg (raw e)) (s.miss (request cfg (raw e))))
    {scope disk} (prior : History scope disk) (file : Bytes) (other : Files) :
    ∃ out, execute cfg s (raw e) salt path = some out ∧
      out = ThorIndexBytes.output e salt path ∧
      ∀ p, scope p = true →
        (publish disk (package scope file out other)).files p =
          if p = file then some out else none := by
  refine ⟨layout (raw e) (expected e) salt path,
    (same cfg s e salt path good cold).trans (ThorIndexState.emitted ..),same_image ..,?_⟩
  intro p hp
  rw [exact_files (retained prior) _ _ hp]
  simp [package,hp]

end ThorIndexReplay
