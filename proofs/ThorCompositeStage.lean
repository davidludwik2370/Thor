import ThorCompositeProject

/- A complete phase observation includes the first rejected or suspended
   request. Build failures are different from an optional preparation miss.
   No oracle for the work list, successful builds or cache consistency. -/
namespace ThorCompositeStage
open ThorStageProgram (evaluate Legal)
open ThorStageCache (Key Store Meaning Sound)
open ThorStageSchedule (Task Stream Ready Index key spec schedule step proceed)
open ThorStagePlan (Plan demand discover)
open ThorProjectProgram (Workspace Jobs env Prepared)
open ThorCompositeProject (source Admits)
set_option maxHeartbeats 3000000

structure Request where
  workspace : Workspace
  jobs : Jobs
  ready : Ready
  plan : Plan Key

structure History where
  reads : List ThorStageCache.Read
  enabled : Bool
  index : Index

def evaluateAt (b : Bool) (r : Request) := evaluate b (env r.workspace r.jobs)

def suitable (r : Request) (k : Key) :=
  let item := r.jobs k
  (source r.workspace item.1 item.2).any (ThorStageProgram.matchesKey k item.2)

def present (r : Request) (k : Key) :=
  (ThorProjectProgram.build r.workspace (r.jobs k).1 (r.jobs k).2 k).isSome

theorem agrees (r k) : present r k = suitable r k := by
  apply Bool.eq_iff_iff.mpr
  simp only [present,suitable,Option.isSome_iff_exists,
    ThorProjectProgram.admission,Legal,Option.any_eq_true,ThorCompositeProject.original,
    Admits,ThorCompositeProject.input,ThorStageProgram.matchesKey,ThorProjectProgram.atSite]
  grind

-- Demand includes required work in both arms of an unresolved runtime
-- branch. Permission checking precedes optional residualization.
def passes (r : Request) := (demand r.plan).all (fun j => suitable r (key j))

theorem permitted {r} (ok : passes r) {j} (m : j ∈ demand r.plan) :
    ∃ p, ThorProjectProgram.Available r.workspace (r.jobs (key j)).1 ∧
      Legal (env r.workspace r.jobs (key j)) (key j) p := by
  have e := List.all_eq_true.mp ok j m
  rw [← agrees] at e
  exact (Option.isSome_iff_exists.mp e).imp fun _ => (ThorProjectProgram.admission ..).mp

theorem prepared {r} (ok : passes r) :
    Prepared r.workspace r.jobs r.ready (demand r.plan) := by
  unfold passes at ok
  generalize demand r.plan = jobs at *
  induction jobs with
  | nil => trivial
  | cons j js ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    exact ⟨fun _ => Option.isSome_iff_exists.mp (by rw [← agrees] at ok; exact ok.1),
      fun _ => ih ok.2⟩

-- A prior candidate is only an index into records committed in this
-- history. A read may bypass, evict or present an unrelated packet.
def record (r : Request) (db : Store) (x : ThorStageCache.Read) : Store :=
  if !x.keep then [] else if x.enabled && present r x.key then
    ThorStageCache.publish db x.key
      (ThorStageCache.fetch db x.key x.candidate (fun _ => evaluateAt true r x.key))
  else db

theorem invariant (r xs) {db} (ok : Sound (evaluateAt true r) db) :
    Sound (evaluateAt true r) (List.foldl (record r) db xs) := by
  induction xs generalizing db with
  | nil => exact ok
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    unfold record
    split
    · exact ThorStageCache.empty _
    · split
      · rw [ThorStageCache.reuse ok _ _ rfl]
        exact ThorStageCache.recording ok _
      · exact ok

def saved (r : Request) (h : History) := h.reads.foldl (record r) []
theorem sound (r h) : Sound (evaluateAt true r) (saved r h) :=
  invariant r h.reads (ThorStageCache.empty _)

def original (r : Request) : Option Stream :=
  if passes r then some (spec (evaluateAt false r) r.ready (demand r.plan)) else none

def run (r : Request) (h : History) : Option Stream :=
  let tasks := discover r.plan false []
  if tasks.all (fun j => present r (key j)) then
    some (schedule (evaluateAt true r) r.ready h.enabled h.index (saved r h) tasks)
  else none

theorem replay (r h) : run r h = original r := by
  have eq : (discover r.plan false []).all (fun j => present r (key j)) = passes r := by
    simp only [ThorStagePlan.once,passes,agrees]
  simp only [run,eq,original]
  split
  · rename_i ok
    exact congrArg some (ThorProjectProgram.replay (prepared ok) (sound r h) h.enabled h.index)
  · rfl

theorem stale {r j} (mem : j ∈ demand r.plan)
    (bad : ¬ ThorPermitGraph.Valid (r.jobs (key j)).2.db
      (r.jobs (key j)).2.shapes (r.jobs (key j)).2.nodes) (h) : run r h = none := by
  rw [replay,original]
  split
  · rename_i ok
    obtain ⟨_,_,proof⟩ := permitted ok mem
    exact (bad proof.1).elim
  · rfl

-- Bind a published row to its source execution. This holds at every
-- position, including a later occurrence of the same job on a cache hit.
theorem delivered {r h rows s out} (ran : run r h = some rows)
    (mem : (s,ThorStageExecute.Result.ready out) ∈ rows) :
    ∃ j ∈ demand r.plan, j.facts.site = s ∧
      ∃ v, evaluateAt false r (key j) = some (.ok v) ∧
      ThorStageMaterial.emit j.facts.constant v = some out ∧
      ∀ pool, (ThorStageMaterial.execute pool out).1 = some v ∧
        (ThorStageMaterial.execute pool out).2.length = pool.length +
          (if j.facts.constant then 0 else ThorStageSnapshot.count v.shape) := by
  rw [replay,original] at ran
  split at ran <;> try contradiction
  cases ran
  generalize demand r.plan = jobs at mem ⊢
  induction jobs with
  | nil => contradiction
  | cons j js ih =>
    rw [spec] at mem
    rcases List.mem_cons.mp mem with hit | later
    · refine ⟨j,List.mem_cons_self,?_,?_⟩
      · exact (congrArg Prod.fst hit).symm
      have eq : step (evaluateAt false r) r.ready j = .ready out :=
        (congrArg Prod.snd hit).symm
      unfold step ThorStageExecute.stage at eq
      split at eq <;> try contradiction
      cases ev : evaluateAt false r (key j) with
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
          exact ⟨v,rfl,write,ThorStageMaterial.materialized write⟩
    · split at later <;> try contradiction
      obtain ⟨t,m,a⟩ := ih later
      exact ⟨t,List.mem_cons_of_mem _ m,a⟩

end ThorCompositeStage
