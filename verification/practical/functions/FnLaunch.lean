import FnTeams

namespace Practical.CheckedFn.Launch
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Program Practical.Calls Workers History Safety
open Teams
set_option autoImplicit false

-- Derive a checked worker entry from the actual parent state, before
-- any wait. This applies even if that worker never returns a value.
theorem dispatch {t : Team} {s h j} (ok : check t h) (ran : Prefix t h s)
    (todo : j ∈ s.todo) :
    ∃ job, t.jobs j = some job ∧
      (path (.local 0) job.input).current s.pool.heap ∧
      job.input.window.present s.pool.heap.shared ∧
      Targets.Eval job.atSite.env job.atSite.expr (some job.target) ∧
      ∀ key, Targets.Eval job.atSite.env job.atSite.expr (some key) →
        ∃ r, Graph.find t.cat key = some r ∧
          Functions.PureBody (Activation.body (Consensus.input s.pool job) r.code) ∧
          Dispatch.shape (Graph.head t.cat r) (Consensus.input s.pool job) r.code := by
  obtain ⟨_,_,pass⟩ := reached ok ran
  obtain ⟨_,hit,_⟩ := covers pass (send todo).1
  have sent := agreement hit
  simp only [Teams.step,Pool.step,bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,⟨job,found,_,_,_,approved,_⟩,_⟩ := hit
  have available : SourcePlace.Calls.Replay.Loans.available s.pool.heap
      (path (.local 0) job.input) := by simpa [Consensus.check,found] using sent
  have facts : Batch.approve t.cat job.atSite (Consensus.input s.pool job) ∧
      job.atSite.active ∧ ¬Targets.walk job.atSite.env job.atSite.expr (fun v => v != some job.target) :=
    by simpa [Consensus.input,guard,and_assoc,← Bool.not_eq_true] using approved
  obtain ⟨now,live⟩ := SourcePlace.Calls.Replay.Loans.live.mp available
  have evidence := (Bool.and_eq_true_iff.mp facts.1).2
  rw [facts.2.1] at evidence
  refine ⟨job,found,now,live,?_,?_⟩
  · apply Classical.byContradiction
    intro missed
    apply facts.2.2
    simp only [Targets.verify,Bool.not_true,Bool.false_or] at evidence
    apply Targets.sufficient (Targets.monotone evidence (fun _ _ _ => rfl))
    intro v ev
    exact bne_iff_ne.mpr (fun eq => missed (eq ▸ ev))
  · intro k actual
    have yes := Targets.invoke evidence actual
    cases present : Graph.find t.cat k with
    | none => rw [present] at yes; contradiction
    | some r =>
      rw [present] at yes
      obtain ⟨checked,shape⟩ := Bool.and_eq_true_iff.mp yes
      exact ⟨r,rfl,Activation.pureBody checked,shape⟩

-- The lane assignment and independent job scheduler use the same
-- logical extent. Only assign a schedule after worker selection succeeds.
open Source.Raw.ParallelMap in
theorem assignment {t : Teams.Team} {b : Source.Raw.ParallelMap.Batch} {io n}
    (size : b.count = t.count)
    (selected : ThorHelperWorkers.dispatch (dispatchInput b io) = some n)
    {h} (ok : check t h) {j} (inside : j < t.count) :
    (∃ i, ThorParallel.owns b.count n i j ∧
      (∀ k, ThorParallel.owns b.count n k j → k = i) ∧
      (ThorParallel.localRun (ThorHelperWorkers.pending (dispatchInput b io) n) io.created i =
        !ThorParallel.remote (ThorHelperWorkers.pending (dispatchInput b io) n) io.created i)) ∧
    ∃ job, t.jobs j = some job ∧ job.input.window.present h.shared := by
  obtain ⟨job,hit,_,valid,_⟩ := dispatch ok .first (j := j) (List.mem_range.mpr inside)
  exact ⟨assignedOnce b io selected (size.symm ▸ inside),job,hit,valid⟩

end Practical.CheckedFn.Launch
