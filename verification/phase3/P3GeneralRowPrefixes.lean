import P3GeneralRowLabels

namespace Production.Standard.General.History.Origins
open Contracts.Rows.Caller
set_option autoImplicit false

variable {plans : Scripts} {e : Entry} {code : List Op}
  {q k : Flow.Config (machine plans e)} {trace : Log}

theorem everyPrefix (prefixRun : Safety.Recorded (labels plans e code) q trace k)
    (start : Remaining code q) : Remaining code k ∧
    ∀ x ∈ trace, bindings code x.1 = some x.2 := by
  induction prefixRun with
  | nil => exact ⟨start,by simp⟩
  | cons action _ _ ih =>
    obtain ⟨_,_,lookup,rest⟩ := advance start action
    obtain ⟨endState,each⟩ := ih rest
    refine ⟨endState,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact lookup
    · exact each x later

theorem reconstructed (ran : Segment (paths code) q (trace.map Prod.fst) k)
    (defined : ∀ x ∈ trace, bindings code x.1 = some x.2) :
    Safety.Recorded (labels plans e code) q trace k := by
  induction trace generalizing q with
  | nil =>
    cases ran
    exact .nil _
  | cons head tail ih =>
    obtain ⟨r,ns⟩ := head
    simp only [List.map_cons] at ran
    cases ran with
    | more tried safe rest =>
      rename_i edge
      have source := defined _ (.head _)
      have eq : ns = (labels plans e code).binds q edge := by
        simp only [labels]
        change bindings code (row (paths code) q edge) = some ns at source
        rw [source]
        rfl
      subst ns
      exact .cons tried safe (ih rest (fun x h => defined x (.tail _ h)))

variable {steps : Nat} {receipt : Receipt}

-- Proper is universal over attempts and finite prefixes of this
-- branch, even though the executable witness is a single finite run.
theorem proper (ok : checkOne plans e steps code = some receipt) :
    Safety.Proper (labels plans e code) (fun q => q = beginState plans e code) := by
  constructor
  · apply Vetting.byInvariant (inv := Remaining (plans := plans) (e := e) code)
    refine ⟨⟨_,rfl⟩,?_,?_⟩
    · rintro _ rfl
      exact begins ok
    rintro s pending _ _ _ ⟨edge,tried,rfl,rfl,rfl⟩
    have step := advance pending tried
    exact ⟨step.1,step.2.2.2⟩
  · rintro s xs t rfl run edge tried
    exact (advance (everyPrefix run (begins ok)).1 tried).2.1

theorem exactLabels (ok : checkOne plans e steps code = some receipt) :
    ∃ k, Safety.Recorded (labels plans e code) (beginState plans e code) receipt.events k ∧
      Flow.first (m := machine plans e) k = .inl (.returned []) ∧
      k.1.shared = receipt.result.shared ∧
      Pure.Tracked ⟨Literal.initial,1⟩ [] receipt.events [] := by
  obtain ⟨run,exit,ledger,names⟩ := oneHistory ok
  obtain ⟨_,_,k,trace,stop,heap⟩ := Recorded.exactTrace run
  exact ⟨k,reconstructed trace names,by rw [stop,exit],heap,ledger⟩

end Production.Standard.General.History.Origins
