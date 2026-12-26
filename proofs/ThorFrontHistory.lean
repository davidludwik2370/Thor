import ThorFrontUnified

/- Model complete identity, rather than a path or a hash. Histories
   start empty. A request may interleave arbitrary offsets, misses,
   partial results, worker snapshots and changes of the source image. -/
namespace ThorFrontHistory
open ThorFrontCatalog ThorFrontFiles ThorFrontApply ThorFrontDiscovery
open ThorFrontProject ThorFrontBodies
open ThorFrontCache (State Valid Reply empty ask batch)

deriving instance DecidableEq for ThorFrontDiscovery.Image

structure Input where
  image : Image
  root : String
  flags : Flags
  deriving DecidableEq

def load (s : Input) : Option (World × Project) := do
  guard (valid s.image)
  let dirs ← ThorFrontGraph.packages s.image s.root
  let hs ← ThorFrontGraph.headers s.image dirs
  let c ← ThorFrontCatalog.read hs s.flags
  let w ← assemble c
  let p ← collect w.catalog
  return (w,p)

inductive Query where
  | symbol (site : Location)
  | body (key : Key)
  deriving DecidableEq, Repr

inductive Result where
  | outside
  | symbol (value : Answer)
  | body (value : Option ThorFrontExpr.Trace)
  deriving DecidableEq, Repr

def respond (w : World) (p : Project) : Query → Result
  | .symbol k => .symbol (resolve w.catalog p k)
  | .body k => .body (analyze w k)

def cold (s : Input) (q : Query) : Reply Result :=
  ⟨match load s with
    | none => .outside
    | some (w,p) => respond w p q, []⟩

abbrev Cache := State Query Result

inductive Event where
  | read (key : Query)
  | cut (key : Query) (tentative : Result) (needs : List Nat)
  | track (enable : Bool)
  | worker (serial idle : Bool)
  | refresh (input : Input)
  | reset

-- An incomplete answer is never committed. A refused fork does not
-- export the parent. Start that worker with no inherited answers.
def step (s : Input) (cache : Cache) : Event → Input × Cache
  | .read k => (s,(ask (cold s) cache k).2)
  | .cut k v ds => (s,ThorFrontCache.finish cache k ⟨v,ds⟩ false)
  | .track b => (s,ThorFrontCache.mode cache b)
  | .worker serial idle =>
    if ThorFrontMemo.run ThorFrontMemo.freeze
        {serial,idle,demanded := !cache.pending.isEmpty}
    then (s,ThorFrontCache.fork cache)
    else (s,empty false)
  | .refresh other => (other,if s = other then cache else empty false)
  | .reset => (s,empty false)

def run (s : Input) (cache : Cache) : List Event → Input × Cache
  | [] => (s,cache)
  | e::es =>
    let (t,c) := step s cache e
    run t c es

theorem changed {s t : Input} (diff : s ≠ t) (c : Cache) :
    step s c (.refresh t) = (t,empty false) := by simp [step,diff]

theorem tentative (s c k v ds) :
    ThorFrontCache.lookup (step s c (.cut k v ds)).2 = ThorFrontCache.lookup c := by
  change ThorFrontCache.lookup (ThorFrontCache.note c ds) = _
  unfold ThorFrontCache.note
  split <;> rfl

theorem advance {s c} (ok : Valid (cold s) c) (e : Event) :
    Valid (cold (step s c e).1) (step s c e).2 := by
  cases e with
  | read k => exact (ThorFrontCache.answer ok k).2.1
  | cut k v ds => exact (ThorFrontCache.cutoff ok k ⟨v,ds⟩).1
  | track b => exact ThorFrontCache.modeValid ok b
  | reset => exact ThorFrontCache.initial _ _
  | refresh other =>
    by_cases eq : s = other
    · subst other; simpa [step] using ok
    · rw [changed eq]; exact ThorFrontCache.initial _ _
  | worker serial idle =>
    rw [step]
    split
    · rename_i gate
      exact ThorFrontCache.forkValid ok {serial,idle} gate
    · exact ThorFrontCache.initial _ _

theorem invariant {s c} (ok : Valid (cold s) c) (es : List Event) :
    Valid (cold (run s c es).1) (run s c es).2 := by
  induction es generalizing s c with
  | nil => exact ok
  | cons e _ ih => exact ih (advance ok e)

theorem history (s : Input) (es : List Event) :
    Valid (cold (run s (empty false) es).1) (run s (empty false) es).2 :=
  invariant (ThorFrontCache.initial _ _) es

theorem loaded {img root flags a b w ns p}
    (ok : ThorFrontUnified.verify img root flags a b = some (w,ns,p)) :
    load ⟨img,root,flags⟩ = some (w,p) := by
  obtain ⟨chk,built,_⟩ := ThorFrontUnified.components ok
  have computed := ThorFrontClosure.fromReport chk
  simp [ThorFrontClosure.compute,guard,Option.bind_eq_some_iff] at computed
  obtain ⟨v,d,dirs,hs,headers,c,raw,world,_⟩ := computed
  simp [load,guard,v,dirs,headers,raw,world,built]

-- There is no Valid premise here. A caller can pick any sequence of
-- identifier and specialization queries, including other files or binders.
theorem independent {s w p} (ready : load s = some (w,p))
    (start : Input) (es : List Event) {c}
    (ended : run start (empty false) es = (s,c)) (qs : List Query) :
    (batch (cold s) c qs).1 = qs.map (respond w p) := by
  have valid := history start es
  rw [ended] at valid
  rw [(ThorFrontCache.replay valid qs).1]
  simp [cold,ready]

-- Derive the complete graph before any native reports are supplied.
-- Every permutation, subset or repetition of its keys returns the
-- computed specializations after any history ending on this image.
theorem complete {s w p bound} (ready : load s = some (w,p))
    (fin : ThorFrontClosure.Finite w bound) (defined : ThorFrontClosure.Defined w) :
    ∃ ns, ThorFrontClosure.compute s.image s.root s.flags (bound+1) = some (w,ns) ∧
      Closed w ns ∧ (∀ k, k ∈ ns.map Prod.fst ↔ Reached w k) ∧
      ∀ start es c, run start (empty false) es = (s,c) →
        ∀ demands : Nodes, (∀ d ∈ demands, d ∈ ns) →
          (batch (cold s) c (demands.map fun d => Query.body d.1)).1 =
            demands.map (fun d => Result.body (some d.2)) := by
  obtain ⟨ns,done,closed,keys⟩ := ThorFrontClosure.total fin defined
  refine ⟨ns,?_,closed,keys,?_⟩
  · simp [load,guard,Option.bind_eq_some_iff] at ready
    obtain ⟨v,d,dirs,hs,headers,c,raw,world,_⟩ := ready
    simp [ThorFrontClosure.compute,guard,v,dirs,headers,raw,world,done]
  · intro start es c ended demands subset
    rw [independent ready start es ended,List.map_map]
    apply List.map_congr_left
    intro d mem
    exact congrArg Result.body (closed _ _ (subset d mem)).1

theorem names {s w p} (ready : load s = some (w,p))
    (start : Input) (es : List Event) {c} (ended : run start (empty false) es = (s,c))
    {f i n r} (file : fetch p f = some i) (row : i.wire[n]? = some r)
    (name : r.kind ∈ ["Ident","PolyType","Selector"]) :
    (replay w.catalog p).lookup (f,n) = some (resolve w.catalog p (f,n)) ∧
    (ask (cold s) c (.symbol (f,n))).1 = .symbol (resolve w.catalog p (f,n)) := by
  refine ⟨answered (siteOfRow file row name),?_⟩
  simpa [batch,respond] using independent ready start es ended [.symbol (f,n)]


theorem session {img root flags a b w ns p}
    (ok : ThorFrontUnified.verify img root flags a b = some (w,ns,p))
    (start : Input) (es : List Event) {c}
    (ended : run start (empty false) es = (⟨img,root,flags⟩,c))
    (qs : List Query) :
    (batch (cold ⟨img,root,flags⟩) c qs).1 = qs.map (respond w p) := by
  exact independent (loaded ok) start es ended qs

theorem reachable {img root flags a b w ns p}
    (ok : ThorFrontUnified.verify img root flags a b = some (w,ns,p))
    (start : Input) (es : List Event) {c}
    (ended : run start (empty false) es = (⟨img,root,flags⟩,c))
    (k : Key) (path : Reached w k) :
    ∃ t, (ask (cold ⟨img,root,flags⟩) c (.body k)).1 = .body (some t) ∧
      ∀ r ∈ ThorFrontUnified.reports a b, ∃ row ∈ r.rows,
        ThorFrontCompose.agrees k t row ∧
        (∀ ref, ref ∈ row.links ↔ ref ∈ t.refs) := by
  obtain ⟨t,res,passes⟩ := ThorFrontUnified.bindings ok path
  have value := session ok start es ended [.body k]
  refine ⟨t,by simpa [batch,respond,res] using value,?_⟩
  intro r mem
  obtain ⟨row,member,good,_,_,links,_⟩ := passes r mem
  exact ⟨row,member,good,links⟩

theorem symbols {img root flags a b w ns p}
    (ok : ThorFrontUnified.verify img root flags a b = some (w,ns,p))
    (start : Input) (es : List Event) {c}
    (ended : run start (empty false) es = (⟨img,root,flags⟩,c))
    (k : Location) (site : k ∈ sites p) :
    ∀ r ∈ [a,b], ∀ v, (k,v) ∈ r.data.trace ↔
      (ask (cold ⟨img,root,flags⟩) c (.symbol k)).1 = .symbol v := by
  have value := session ok start es ended [.symbol k]
  simp only [batch,List.map,respond,List.cons.injEq,and_true] at value
  intro r mem v
  rw [ThorFrontUnified.lookup ok site r mem v,value]
  exact Result.symbol.injEq _ _ |>.symm.to_iff

end ThorFrontHistory
