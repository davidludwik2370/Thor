import P3WorkerProofs

/- Every successful static prefix reserves mutually compatible loans.
   A normal exit needs exactly one free after all the obligations end.
   This does not assume any particular interleaving at runtime. -/
namespace Production.Standard.Workers
open PartC
set_option autoImplicit false

def Valid (s : Own) := compatible s.outstanding

theorem submitting {s key how cb next} (was : Valid s)
    (step : s.submit key how cb = some next) : Valid next := by
  simp only [Own.submit,bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,jobs,add,result⟩ := step
  have ok := compatibleReserve was add
  cases how <;> cases result <;> first | exact ok | simp [Valid,Own.outstanding,compatible]

theorem finishing {s key take next} (was : Valid s)
    (step : s.finish key take = some next) : Valid next := by
  simp only [Own.finish,bind,Option.bind_eq_some_iff] at step
  obtain ⟨rest,done,result⟩ := step
  have ok := compatibleComplete was done
  cases rest <;> cases result <;> exact ok

theorem preserved {s op next} (was : Valid s)
    (step : s.step op = some next) : Valid next := by
  cases op with
  | submit => exact submitting was step
  | finish => exact finishing was step
  | print =>
    simp only [Own.step] at step
    split at step <;> cases step
    exact was
  | free =>
    rw [(onlyOwner step).2]
    simp [Valid,Own.outstanding,compatible]

theorem always {s next : Own} {ops : List Op} (was : Valid s)
    (path : ops.foldlM Own.step s = some next) : Valid next := by
  induction ops generalizing s with
  | nil => cases path; exact was
  | cons op ops ih =>
    obtain ⟨mid,yes,more⟩ := Option.bind_eq_some_iff.mp path
    exact ih (preserved was yes) more

-- This lemma applies even at a partially executed list of deferred
-- actions. The suffix is never consulted to justify an earlier access.
theorem everyPrefix {p : Program} {before rest : List Op}
    (good : checked p = true) (eq : p.ops = before ++ rest) :
    ∃ s, before.foldlM Own.step Own.held = some s ∧ Valid s ∧
         rest.foldlM Own.step s = some Own.gone := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq,eq,List.foldlM_append] at good
  obtain ⟨state,hit,ok⟩ := Option.bind_eq_some_iff.mp good.2
  exact ⟨state,hit,always (by simp [Valid,Own.outstanding,compatible]) hit,ok⟩

theorem cannotResume (op : Op) : Own.step .gone op = none := by
  cases op <;> rfl

theorem uniqueCleanup {p : Program} {earlier later : List Op} {site : Site}
    (good : checked p = true) (eq : p.ops = earlier ++ .free site :: later) :
    earlier.foldlM Own.step Own.held = some Own.held ∧ later = [] := by
  obtain ⟨state,hit,_,ok⟩ := everyPrefix good eq
  obtain ⟨next,taken,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl,rfl⟩ := onlyOwner taken
  refine ⟨hit,?_⟩
  cases later with
  | nil => rfl
  | cons head tail =>
    obtain ⟨_,resume,_⟩ := Option.bind_eq_some_iff.mp last
    rw [cannotResume] at resume
    contradiction

private theorem fromLive {s op} (live : s ≠ Own.gone)
    (last : s.step op = some .gone) : ∃ p, op = .free p := by
  cases op with
  | free p => exact ⟨p,rfl⟩
  | print =>
    simp only [Own.step] at last
    split at last <;> simp_all
  | submit p key how cb =>
    simp only [Own.step,Own.submit,bind,Option.bind_eq_some_iff] at last
    obtain ⟨_,_,_,_,result⟩ := last
    cases how <;> cases result
  | finish =>
    simp only [Own.step,Own.finish,bind,Option.bind_eq_some_iff] at last
    obtain ⟨rest,_,result⟩ := last
    cases rest <;> cases result

private theorem reachesRelease {s : Own} {ops : List Op} (live : s ≠ .gone)
    (endState : ops.foldlM Own.step s = some Own.gone) :
    ∃ earlier site, ops = earlier ++ [.free site] := by
  induction ops generalizing s with
  | nil => cases endState; contradiction
  | cons op rest ih =>
    obtain ⟨next,ok,suffixStep⟩ := Option.bind_eq_some_iff.mp endState
    by_cases gone : next = .gone
    · subst next
      obtain ⟨p,rfl⟩ := fromLive live ok
      cases rest with
      | nil => exact ⟨[],p,rfl⟩
      | cons =>
        obtain ⟨_,resume,_⟩ := Option.bind_eq_some_iff.mp suffixStep
        rw [cannotResume] at resume
        contradiction
    · obtain ⟨earlier,p,rfl⟩ := ih gone suffixStep
      exact ⟨op::earlier,p,rfl⟩

theorem cleanup {p : Program} (good : checked p) :
    ∃ earlier site, p.ops = earlier ++ [.free site] ∧
      earlier.foldlM Own.step Own.held = some Own.held := by
  have facts := good
  simp only [checked,Bool.and_eq_true,beq_iff_eq] at facts
  obtain ⟨before,site,steps⟩ := reachesRelease (by decide : Own.held ≠ .gone) facts.2
  exact ⟨before,site,steps,(uniqueCleanup good steps).1⟩

end Production.Standard.Workers
