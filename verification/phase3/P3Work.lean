import P3FlowChecks

/- An explicit evaluation uses the same transitions as its runtime
   counterpart. An impermissible memory operation terminates the host
   computation with a failure. It cannot masquerade as an infinite job. -/
namespace Production.Standard.Flow
open PartC
set_option autoImplicit false

variable {m : Machine}

def hostStep (q : Config m) : Tick (Config m) :=
  match first q with
  | .inl reason => .halt reason q.1.shared
  | .inr e =>
    if passes q.1 e.access then .advance e.out e.after
    else .halt (.failed "invalid host access") q.1.shared

def work (q : Config m) : Host.Process :=
  ⟨Config m,q,fun _ => hostStep⟩

def Answer.host (x : Answer) : Host.End := ⟨x.output,x.result,x.shared⟩

theorem sameSteps {n q answer} (ran : finish (m := m) n q = some answer)
    (start : Config m) (clock : Nat) :
    Host.Process.eval (work start) n clock q = some answer.host := by
  induction n generalizing q answer clock with
  | zero => contradiction
  | succ n ih =>
    rw [finish] at ran
    refine (Host.Process.eval.eq_2 (work start) clock q n).trans ?_
    have reduced : (work start).step clock q = hostStep q := rfl
    rw [reduced]
    unfold hostStep
    split at ran <;> rename_i step
    · cases ran
      rw [step]; rfl
    · rw [step]
      split at ran
      · rename_i checked
        obtain ⟨z,done,rfl⟩ := Option.map_eq_some_iff.mp ran
        simp only [checked,↓reduceIte,ih done,Option.map_some]
        rfl
      · contradiction

theorem completed {n q answer} (ran : finish (m := m) n q = some answer) :
    Host.Process.result (work q) = some answer.host :=
  Host.Process.finished.mpr ⟨n,sameSteps ran q 0⟩

theorem badAccess {q : Config m} {e} (step : first q = .inr e)
    (bad : passes q.1 e.access = false) :
    Host.Process.result (work q) = some ⟨[],.failed "invalid host access",q.1.shared⟩ := by
  apply Host.Process.finished.mpr
  exact ⟨1,by simp [Host.Process.eval,work,hostStep,step,bad]⟩

theorem answered {q : Config m} {n answer} (ran : finish (m := m) n q = some answer)
    {mode values} (returned : Host.answer mode answer.result = some values)
    (w es site next) :
    resolve w es (.demand mode site (work q) next) =
      resolve w (es ++ answer.output) (next values answer.shared) := by
  rw [resolve,completed ran]
  simp only [Answer.host,returned]

theorem refused {q : Config m} {mode} {reason : Stop}
    (failed : first q = .inl reason) (no : Host.answer mode reason = none)
    (w es site next) :
    resolve w es (.demand mode site (work q) next) = some (badJob site reason) := by
  have done : finish 1 q = some ⟨[],reason,q.1.shared⟩ := by simp [finish,failed]
  rw [resolve,completed done]
  simp only [Answer.host,no]

end Production.Standard.Flow
