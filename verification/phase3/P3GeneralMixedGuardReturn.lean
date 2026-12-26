import P3GeneralMixedResumption

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

variable {s t : Suspended} {k p : Site} {b : Bool} {a : Invocation}

-- The current script is preferred if it already has the observed
-- result. In particular later independent choices are retained.
theorem retainSuffix (plan : Plan) (matchesNow : compatible plan.toScript p b plan.toScript) :
    follow plan p b = some plan.toScript := by
  simp [follow,List.find?,matchesNow]

theorem followsReturn (ok : resumeFlag s k p b = some t) :
    ∃ call, s.plan.calls.lookup p = some call ∧ call.bound = some (.flag k p) ∧
    s.cursor.todo = restAt s.plan.toScript p ∧
    t.plan.toScript ∈ s.plan.toScript :: s.plan.alternatives ∧
    t.plan.alternatives = s.plan.alternatives ∧
    t.plan.outcomes.lookup p = some b ∧ t.plan.calls.lookup p = some call ∧
    t.plan.saved.lookup p = s.plan.saved.lookup p ∧
    earlier t.plan.toScript p = earlier s.plan.toScript p ∧
    t.plan.code.count (.visit p) = 1 ∧
    t.cursor = {s.cursor with todo := restAt t.plan.toScript p} ∧
    t.pending = none ∧ t.views = s.views := by
  unfold resumeFlag at ok
  obtain ⟨call,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨dst,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp [guard,failure] at valid
  unfold follow at found
  have chosen := List.find?_some found
  simp only [compatible,Bool.and_eq_true,beq_iff_eq] at chosen
  obtain ⟨⟨⟨⟨value,same⟩,facts⟩,past⟩,once⟩ := chosen
  exact ⟨call,hit,valid.1,valid.2,List.mem_of_find?_eq_some found,rfl,value,
    same.trans hit,facts,past,once,rfl,rfl,rfl⟩

-- Returning a guard neither transfers a new result allocation nor
-- resets the callee counter. Keep the heap reached by the callee.
theorem resumesWithGuard {pr : Program} {e : Flow.Move (machine pr)} {h n charges}
    (pending : s.pending = some (.flag k p))
    (step : Flow.Tried (machine pr) (readyAt pr h s n (.flag b)) e)
    (ok : names pr (readyAt pr h s n (.flag b)) e = some charges) :
    ∃ u, resumeFlag s k p b = some u ∧ charges = [] ∧
      e.after = (h,.caller u n) ∧ e.access = none ∧ e.out = none ∧
      u.plan.outcomes.lookup p = some b ∧ earlier u.plan.toScript p = earlier s.plan.toScript p := by
  obtain ⟨u,accepted,after,access,out⟩ := resumes step ok
  unfold publish at accepted
  rw [pending] at accepted
  obtain ⟨z,hit,eq⟩ := Option.bind_eq_some_iff.mp accepted
  cases eq
  obtain ⟨_,_,_,_,_,_,flag,_,_,past,_⟩ := followsReturn hit
  exact ⟨_,hit,rfl,after,access,out,flag,past⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
