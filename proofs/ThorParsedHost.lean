import ThorParsedDemand

/- Actual requests, preparation and cache population. No job table,
   initial cache soundness argument, helper result or store oracle.
   External reads describe candidate delivery and eviction only. -/
namespace ThorParsedHost
open ThorParsedJobs
open ThorParsedDemand (Work build)
open ThorStagePlan (demand discover)
open ThorStageCache (Key Store Read Meaning Sound complete)
open ThorStageSchedule (Task spec step key schedule Stream)
open ThorStageExecute (Result)
open ThorFrontProject (Project)
open ThorFrontCatalog (Catalog)
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

abbrev History := List Read × Bool × ThorStageSchedule.Index
def cold : History := ([],false,fun _ => none)

-- An earlier read can commit only a successful complete packet. Nominal
-- candidate contents alone never put a value into the committed set.
def remember (f : Meaning) (db : Store) (r : Read) :=
  if r.keep then
    if r.enabled then ThorStageCache.publish db r.key
      (ThorStageCache.fetch db r.key r.candidate (fun _ => f r.key)) else db
  else []

theorem invariant (f : Meaning) (xs : List Read) {db} (ok : Sound f db) :
    Sound f (xs.foldl (remember f) db) := by
  induction xs generalizing db with
  | nil => exact ok
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    unfold remember
    split
    · split
      · rw [ThorStageCache.reuse ok _ _ rfl]
        exact ThorStageCache.recording ok _
      · exact ok
    · exact ThorStageCache.empty _

def execute (c : Catalog) (p : Project) (o : Settings) (h : History) (w : Work) :=
  let f := produce true c p o
  let db := h.1.foldl (remember f) []
  schedule f complete h.2.1 h.2.2 db (discover w false [])

theorem replay (c p o h w) :
    execute c p o h w = spec (produce false c p o) complete (demand w) := by
  unfold execute
  rw [ThorStageSchedule.replay (invariant _ _ (ThorStageCache.empty _)),equivalent]

def interpret (native : Bool) (img : ThorFrontDiscovery.Image) (root : String) (flags : ThorFrontFiles.Flags) (fuel limit : Nat) (o : Settings) (h : History) :
    Option Stream := do
  let (w,fs,es) ← ThorParsedTargets.derive img root flags fuel limit
  let p := ThorSemanticScope.project fs
  guard (ThorParsedMandatory.verdict img root flags fuel limit == .allow)
  let jobs ← build w.catalog p o es
  if native then return execute w.catalog p o h jobs
  return spec (produce false w.catalog p o) complete (demand jobs)

theorem program (img root flags fuel limit o h) :
    interpret true img root flags fuel limit o h = interpret false img root flags fuel limit o cold := by
  simp [interpret,replay]

theorem demanded {c p o h w site out} (mem : (site,Result.ready out) ∈ execute c p o h w) :
    ∃ j ∈ demand w, j.facts.site = site ∧
      ∃ v, produce true c p o (key j) = some (.ok v) ∧
        ThorStageMaterial.emit j.facts.constant v = some out := by
  rw [replay,← equivalent] at mem
  generalize demand w = jobs at mem ⊢
  induction jobs with
  | nil => contradiction
  | cons j js ih =>
    rw [spec] at mem
    rcases List.mem_cons.mp mem with hit | later
    · refine ⟨j,List.mem_cons_self,(congrArg Prod.fst hit).symm,?_⟩
      have eq : step (produce true c p o) complete j = .ready out := (congrArg Prod.snd hit).symm
      unfold step ThorStageExecute.stage at eq
      split at eq <;> try contradiction
      cases ev : produce true c p o (key j) with
      | none => rw [ev] at eq; contradiction
      | some a =>
        rw [ev] at eq
        cases a with
        | error => contradiction
        | ok v =>
          simp only [ThorStageExecute.publish] at eq
          split at eq <;> try contradiction
          split at eq <;> try contradiction
          rename_i z write
          cases eq
          exact ⟨v,rfl,write⟩
    · split at later <;> try contradiction
      obtain ⟨t,m,a⟩ := ih later
      exact ⟨t,List.mem_cons_of_mem _ m,a⟩

theorem delivery {c p o h w site out} (mem : (site,Result.ready out) ∈ execute c p o h w) :
    ∃ j ∈ demand w, j.facts.site = site ∧
      ∃ t v, expression c p (key j).callee.packageId (key j).callee.declaration = some t ∧
        ThorParsedConstant.eval o.settings [] t = some v ∧
        ThorStageMaterial.emit j.facts.constant v = some out ∧
        ∀ pool, (ThorStageMaterial.execute pool out).1 = some v ∧
          (ThorStageMaterial.execute pool out).2.length = pool.length +
            (if j.facts.constant then 0 else ThorStageSnapshot.count v.shape) := by
  obtain ⟨j,m,siteEq,v,done,emit⟩ := demanded mem
  obtain ⟨t,parsed,val⟩ := (computed done).2.2
  exact ⟨j,m,siteEq,t,v,parsed,val,emit,ThorStageMaterial.materialized emit⟩

theorem forced {j : Task} (needed : j.facts.explicitRun ∨ j.facts.constant) (c p o) :
    step (produce false c p o) complete j ≠ .residual :=
  ThorStageExecute.forced needed

theorem stop {j : Task} {o : Settings} {why}
    (start : ThorStageExecute.choose (key j).options j.facts (complete (key j)) = .start)
    (event : ThorStageExecute.interrupt o.events = some why) (c p tail) :
    spec (produce false c p o) complete (j::tail) = [(j.facts.site,.error j.facts.site why)] := by
  have bad : step (produce false c p o) complete j = .error j.facts.site why :=
    ThorStageExecute.noRetry start (interrupted event false c p (key j))
  simp [spec,bad,ThorStageSchedule.record,ThorStageSchedule.proceed]
end ThorParsedHost
