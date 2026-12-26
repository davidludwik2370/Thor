import ThorParsedBlueprint

/- Build one session from the selected project. Jobs retain the enclosing
   specialization, even when distinct demands have the same source extent.
   Only scalar literals substitute into ordinary expression evaluation. -/
namespace ThorParsedLink
open ThorParsedGraph (Entry)
open ThorParsedJobs (Settings)
open ThorParsedHost (History cold)
open ThorParsedRegion (start Start assemble)
open ThorParsedCalls (bindAll references)
open ThorParsedTypes (key)
open ThorFrontCatalog (World)
open ThorFrontProject (Project)
open ThorParsedOperand (Values)
open ThorElabLayout (ABI)
open ThorFrontDiscovery (Image)
open ThorFrontFiles (Flags)
open ThorInvokeProgram (Program Procedure)
open ThorHelperProgram (Op)
open ThorStageSchedule (Stream Task)
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

abbrev Ready := List (ThorTyped.Key × ThorExpressions.Value)

def snapshot : List Task → Stream → Option Ready
  | [],[] => some []
  | j::js,(site,r)::rs => do
    guard (site == j.facts.site)
    let tail ← snapshot js rs
    match r with
    | .residual => return tail
    | .ready (.literal v) =>
      let .raw n := v.shape | none
      guard (n == v.data.length)
      return ((ThorStageSchedule.key j).callee,⟨v.ty,v.data⟩)::tail
    | _ => none
  | _,_ => none

theorem complete {js xs ys} (ok : snapshot js xs = some ys) :
    js.length = xs.length ∧ js.map (·.facts.site) = xs.map Prod.fst ∧
      ∀ x ∈ xs, ThorStageSchedule.proceed x.2 = true := by
  induction js generalizing xs ys with
  | nil => cases xs <;> simp_all [snapshot]
  | cons j js ih =>
    rcases xs with _|⟨⟨s,r⟩,xs⟩
    · contradiction
    rw [snapshot] at ok
    obtain ⟨_,g,p⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest,h,t⟩ := Option.bind_eq_some_iff.mp p
    have eq : s = j.facts.site := by simpa [guard] using g
    obtain ⟨a,b,c⟩ := ih h
    have l : ThorStageSchedule.proceed r := by cases r <;> first | rfl | contradiction
    refine ⟨by simp [a],by simp [b,eq],?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact l
    · exact c _ m

structure Session where
  abi : ABI
  world : World
  project : Project
  entries : List Entry
  ready : Ready

def session (native : Bool) (img : Image) (root : String) (flags : Flags)
    (fuel limit : Nat) (o : Settings) (h : History) : Option Session := do
  let abi ← ThorSemanticLayout.target img
  guard (abi.cfg == o.settings)
  let (original,fs,base) ← ThorParsedTargets.derive img root flags fuel limit
  let (w,es) ← ThorParsedLift.extend original base
  let p := ThorSemanticScope.project fs
  guard (ThorParsedReview.decideAll (ThorParsedReview.checks w.catalog p) == .allow)
  guard (es.all (ThorParsedClosed.all limit w es))
  guard ((es.map Prod.fst).Nodup)
  let jobs ← ThorParsedDemand.build w.catalog p o es
  let xs := if native then ThorParsedHost.execute w.catalog p o h jobs else
    ThorStageSchedule.spec (ThorParsedJobs.produce false w.catalog p o)
      ThorStageCache.complete (ThorStagePlan.demand jobs)
  let ready ← snapshot (ThorStagePlan.demand jobs) xs
  return ⟨abi,w,p,es,ready⟩

theorem replay (img root flags fuel limit o h) :
    session true img root flags fuel limit o h = session false img root flags fuel limit o cold := by
  simp only [session,ite_true,Bool.false_eq_true,ite_false,ThorParsedHost.replay]

theorem checked {native img root flags fuel limit o h s}
    (ok : session native img root flags fuel limit o h = some s) :
    s.abi.cfg = o.settings ∧ (s.entries.map Prod.fst).Nodup ∧
    (∀ e ∈ s.entries, ThorParsedClosed.all limit s.world s.entries e) ∧
    (∀ d ∈ ThorParsedReview.checks s.world.catalog s.project, d = .allow) ∧
    ∃ w fs es, ThorParsedTargets.derive img root flags fuel limit = some (w,fs,es) ∧
      ThorParsedLift.extend w es = some (s.world,s.entries) ∧ es <+: s.entries ∧
      s.project = ThorSemanticScope.project fs := by
  unfold session at ok
  obtain ⟨abi,_,_,a,⟨w,fs,es⟩,d,⟨v,ks⟩,z,_,b,_,c,_,u,_,_,_,_,r⟩ := by
    simp only [bind,Option.bind_eq_some_iff] at ok
    exact ok
  cases r
  refine ⟨by simpa [guard] using a,by simpa [guard] using u,
    List.all_eq_true.mp (by simpa [guard] using c),?_,w,fs,es,d,z,(ThorParsedLift.keeps z).2.1,rfl⟩
  exact (ThorParsedReview.complete _).mp (by simpa [guard] using b)

def values (s : Session) (e : Entry) : Values :=
  s.ready.filterMap fun (k,v) =>
    if k.packageId == e.1.proc.1 &&
      k.specialization == (key s.entries e.1).specialization+1 then
      some (k.declaration,v) else none

theorem specialization {s e i v} (hit : (i,v) ∈ values s e) :
    (⟨e.1.proc.1,i,(key s.entries e.1).specialization+1⟩,v) ∈ s.ready := by
  obtain ⟨⟨⟨f,j,b⟩,x⟩,m,h⟩ := List.mem_filterMap.mp hit
  simp at h
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := h
  exact m

def select (s : Session) (e : Entry) : Option ThorParsedBlueprint.Seed := do
  let x ← start s.abi s.world s.entries s.project e
  let ds ← bindAll x.ctx s.entries s.project e
  let vs := values s e ++ references x.ctx s.entries s.project
  guard (vs.map Prod.fst).Nodup
  return ThorParsedBlueprint.record x ds vs

def activate (s : Session) (e : Entry) : Option Start :=
  (select s e).map ThorParsedBlueprint.expand

def proc (s : Session) (e : Entry) : Option (ThorTyped.Key × Procedure Op) := do
  let d ← assemble (← activate s e)
  return (key s.entries e.1,d)

def link (s : Session) : Option (Program Op) := s.entries.mapM (proc s)

theorem rows {s ds} {es : List Entry} (yes : es.mapM (proc s) = some ds) :
    ds.map Prod.fst = es.map (key s.entries ∘ Prod.fst) ∧
    ∀ e ∈ es, ∃ x d, activate s e = some x ∧ assemble x = some d ∧
      (key s.entries e.1,d) ∈ ds ∧ d.header.profile = x.header.profile := by
  induction es generalizing ds with
  | nil => simp at yes; simp [← yes]
  | cons e es ih =>
    simp only [List.mapM_cons,proc,bind,Option.bind_eq_some_iff] at yes
    obtain ⟨_,⟨x,h,d,f,r⟩,tail,t,v⟩ := yes
    cases v
    cases r
    obtain ⟨a,b⟩ := ih t
    refine ⟨by simp [a],?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨x,d,h,f,List.mem_cons_self,(ThorParsedRegion.assembled f).2.1⟩
    · obtain ⟨z,p,j,k,l,r⟩ := b _ m
      exact ⟨z,p,j,k,List.mem_cons_of_mem _ l,r⟩

end ThorParsedLink
