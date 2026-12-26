import ThorParsedHost

/- Tie the actual project selection to demanded executions and the fresh
   ranges of each emitted constructor, including repeated cache hits. -/
namespace ThorParsedMaterial
open ThorParsedHost
open ThorParsedDemand (build)
open ThorParsedMandatory (admitted verdict handlers)
open ThorParsedReview (checks)
open ThorStageMaterial (emit execute issued allocate)
open ThorParsedJobs (expression)
open ThorStageSchedule (key)
open ThorStageExecute (Result)
open ThorStagePlan (demand)
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

theorem prepared {img root flags fuel limit o h vs}
    (ok : interpret true img root flags fuel limit o h = some vs) :
    ∃ w fs es jobs, ThorParsedTargets.derive img root flags fuel limit = some (w,fs,es) ∧
      (∀ x ∈ checks w.catalog (ThorSemanticScope.project fs), x = .allow) ∧
      (∀ e ∈ es, handlers limit es e) ∧
      build w.catalog (ThorSemanticScope.project fs) o es = some jobs ∧
      vs = ThorParsedHost.execute w.catalog (ThorSemanticScope.project fs) o h jobs := by
  unfold interpret at ok
  obtain ⟨⟨w,fs,es⟩,derived,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,g,keep⟩ := Option.bind_eq_some_iff.mp rest
  have yes : verdict img root flags fuel limit = .allow := by
    simpa [guard] using g
  obtain ⟨w',fs',es',d,a,b⟩ := admitted.mp yes
  rw [derived] at d
  cases d
  obtain ⟨j,work,val⟩ := Option.bind_eq_some_iff.mp keep
  cases val
  exact ⟨w,fs,es,j,derived,a,b,work,rfl⟩

theorem available {img root flags fuel limit o h vs site out}
    (ok : interpret true img root flags fuel limit o h = some vs)
    (hit : (site,Result.ready out) ∈ vs) :
    ∃ w fs es jobs, ThorParsedTargets.derive img root flags fuel limit = some (w,fs,es) ∧
      (∀ x ∈ checks w.catalog (ThorSemanticScope.project fs), x = .allow) ∧
      (∀ e ∈ es, handlers limit es e) ∧
      build w.catalog (ThorSemanticScope.project fs) o es = some jobs ∧
      ∃ j ∈ demand jobs, j.facts.site = site ∧
        ∃ t v, expression w.catalog (ThorSemanticScope.project fs)
          (key j).callee.packageId (key j).callee.declaration = some t ∧
          ThorParsedConstant.eval o.settings [] t = some v ∧
          emit j.facts.constant v = some out ∧
          ∀ pool, (ThorStageMaterial.execute pool out).1 = some v ∧
            (ThorStageMaterial.execute pool out).2.length = pool.length +
              (if j.facts.constant then 0 else ThorStageSnapshot.count v.shape) ∧
            (out = .constructor v →
              (issued v pool ++ issued v (ThorStageMaterial.execute pool out).2).Nodup ∧
              ∀ i ∈ issued v pool, ∀ k ∈ issued v (ThorStageMaterial.execute pool out).2,
                ∀ heap : ThorStageSnapshot.Heap, (fun r => if r = i then none else heap r) k = heap k) := by
  obtain ⟨w,fs,es,jobs,d,a,b,work,rfl⟩ := prepared ok
  obtain ⟨j,m,loc,t,v,read,ev,emit,run⟩ := delivery hit
  refine ⟨w,fs,es,jobs,d,a,b,work,j,m,loc,t,v,read,ev,emit,fun pool =>
    ⟨(run pool).1,(run pool).2,?_⟩⟩
  intro ctor
  subst out
  exact ⟨ThorStageMaterial.independent v v pool,
    fun _ i _ k => ThorStageMaterial.survives v v pool i k⟩
end ThorParsedMaterial
