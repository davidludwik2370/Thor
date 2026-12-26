import P3GeneralMixedCoverage

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- No fuel or observed answer participates in the rule for a source
-- program. A finite report is used below as evidence about that rule.
def reader (api : Public) (required : Context → PartC.Observation → Prop) : Extension.Reader :=
  fun host req => (read host req).map fun p => .accept ⟨machine p,api,required⟩

variable {p : Program} {n : Nat} {rs : List Observation}

theorem pick {i : Nat} {code : Plan} (atIndex : p.plans[i]? = some code) :
    Flow.Tried (machine p) (⟨Literal.initial,1⟩,Mode.choose)
      ⟨none,none,none,beginAt p code⟩ := by
  refine ⟨i,?_⟩
  cases h : p.plans with
  | nil => simp [h] at atIndex
  | cons x xs =>
    rw [h] at atIndex
    change Flow.perform (machine p) _ (next p .choose i) = _
    simp [next,h,atIndex,Flow.perform,beginAt]

theorem mayRun {r : Observation} (hit : report p n = some rs) (inside : r ∈ rs)
    (api : Public) (required : Context → PartC.Observation → Prop) :
    let a := r.trace.answer
    (Flow.behavior (machine p) api required []).may (Flow.initial [] [])
      (.finite a.output a.result a.shared) := by
  obtain ⟨_,_,ordered⟩ := everyPlan hit
  obtain ⟨i,chosen⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨code,here,examined⟩ := Option.bind_eq_some_iff.mp ((ordered i).trans chosen)
  have ran := (Recorded.exactTrace (exactHistory (accounted examined).1).1).1
  obtain ⟨last,body,stop⟩ := Flow.observed ran
  refine ⟨(⟨Literal.initial,1⟩,Mode.choose),rfl,.inl ⟨last,?_,stop⟩⟩
  refine Steps.cons (m := Flow.motion (machine p)) (out := none)
    (r := beginAt p code) (s := last) (es := r.trace.answer.output) ?_ body
  exact ⟨_,pick (p := p) here,by intro a no; contradiction,rfl,rfl⟩

theorem duties {env host request input}
    (entry : Production.Scope.Entry env host request input)
    (checked : review host (Reviewed.canonical input) n = some rs)
    (api : Public) (required : Context → PartC.Observation → Prop) (rest : Flow.Source) :
    ∃ b, language env (Extension.applyTo (reader api required) rest) host request =
        some (input.settings host,.valid b) ∧
      Vetting.Safe b.memory ∧
      ∀ r ∈ rs, b.may (Flow.initial [] [])
        (.finite r.trace.answer.output r.trace.answer.result r.trace.answer.shared) := by
  obtain ⟨program,found,results⟩ := Option.bind_eq_some_iff.mp checked
  refine ⟨Flow.behavior (machine program) api required [],?_,
    (proper (everyPlan results).1).1,fun _ inside => mayRun results inside api required⟩
  exact delivered entry (decided.mpr ⟨.accept ⟨machine program,api,required⟩,
    by simp [reader,found],rfl⟩) rest

end Production.Standard.General.History.SourcePlace.Calls.Mixed
