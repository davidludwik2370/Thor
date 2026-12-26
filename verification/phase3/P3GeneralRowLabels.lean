import P3GeneralOwnerSettlement

namespace Production.Standard.General.History.Origins
open Contracts.Rows Contracts.Rows.Caller
set_option autoImplicit false

variable {plans : Scripts} {e : Entry} {code : List Op}

def labels (plans : Scripts) (e : Entry) (code : List Op) :
    Safety.Labels (machine plans e) where
  paths := paths code
  binds q edge := (bindings code (row (paths code) q edge)).getD []

-- Failure of bindings is not interpreted as an anonymous allocation.
-- Every issued label on an admitted path must come from a successful
-- lookup. This is also required at every proper prefix.
def Remaining (code : List Op) (q : Flow.Config (machine plans e)) : Prop :=
  (∃ c, q.2 = State.running c) ∧
  ∃ n xs answer, Recorded.collect (m := machine plans e) (paths code) n q = some (xs,answer) ∧
    ∀ r ∈ xs, ∃ ns, bindings code r = some ns

variable {q : Flow.Config (machine plans e)} {step : Flow.Move (machine plans e)}

theorem advance (rest : Remaining code q) (tried : Flow.Tried (machine plans e) q step) :
    (∀ op, step.access = some op → Vetting.legal q.1 op) ∧
    current (row (paths code) q step) ∧
    bindings code (row (paths code) q step) = some ((labels plans e code).binds q step) ∧
    Remaining code step.after := by
  obtain ⟨⟨c,ctrl⟩,n,xs,answer,ran,defined⟩ := rest
  obtain ⟨i,move⟩ := tried
  rw [ctrl] at move
  have follow := stays (scripts := plans) (e := e) (h := q.1) (instr := Caller.step c) move
  have one : Flow.first (m := machine plans e) q = .inr step := by
    unfold Flow.first; rw [ctrl]; exact move
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Recorded.collect,one] at ran
    obtain ⟨_,pass,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨rows,out⟩,later,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    simp [guard,failure] at pass
    obtain ⟨_,found⟩ := defined _ (.head _)
    exact ⟨Flow.passesIff.mp pass.1,Recorded.authorizedRow pass.2,
      by simp [labels,found],follow,n,rows,out,later,fun r h => defined r (.tail _ h)⟩

theorem begins {n receipt} (hit : checkOne plans e n code = some receipt) :
    Remaining code (beginState plans e code) := by
  obtain ⟨run,_,_,bound⟩ := oneHistory hit
  refine ⟨⟨_,rfl⟩,n,_,_,run,?_⟩
  intro r mem
  obtain ⟨x,inBody,rfl⟩ := List.mem_map.mp mem
  exact ⟨_,bound x inBody⟩

end Production.Standard.General.History.Origins
