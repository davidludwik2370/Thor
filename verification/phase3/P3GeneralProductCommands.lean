import P3GeneralProductSource

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

-- This is the execution side of the command rules. An observed
-- contract does not by itself establish static admissibility of
-- unexecuted branches or discharge an unrelated source check.
def meaning (p : Program) (api : Public)
    (required : Context → PartC.Observation → Prop) :=
  Flow.behavior (project p).machine api required []

def Describes (host : Platform) (req : Production.Origins.Prepared)
    (api : Public) (required : Context → PartC.Observation → Prop) (r : Report) :=
  ∃ p, program host req = some p ∧
    let b := meaning p api required
    let a := r.receipt.answer
    Vetting.Safe b.memory ∧ b.may (Flow.initial [] []) (.finite a.output a.result a.shared) ∧
    a.result = .returned [] ∧
    Pure.Tracked (beginAt p).1 [] r.receipt.events [] ∧
    ∀ z ∈ r.frames, FromFile host req z ∧ z.claim ∧
      ∃ i, Recovered p ((r.receipt.events.drop i).map Prod.fst) z

theorem describes {host req n r} (ok : inspectSource host req n = some r)
    (api : Public) (required : Context → PartC.Observation → Prop) :
    Describes host req api required r := by
  obtain ⟨p,front,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,h⟩ := evidence done
  have ran := (Recorded.exactTrace (Replay.walked h.trace).1).1
  refine ⟨p,front,(proper done).1,⟨beginAt p,rfl,.inl (Flow.observed ran)⟩,
    h.normal,h.settled,?_⟩
  intro v inside
  exact ⟨(sourceContract ok inside).1,(claimed done inside).2,(claimed done inside).1⟩

-- Select the program from the prepared request, as for the other
-- ownership readers. This remains conditional on source acceptance.
theorem command {host env request input n r}
    (entry : Production.Scope.Entry env host request input)
    (ok : inspectSource host (Reviewed.canonical input) n = some r)
    (api : Public) (required : Context → PartC.Observation → Prop) :
    Describes host (Reviewed.canonical input) api required r ∧
    ∃ p, program host (Reviewed.canonical input) = some p ∧
      ∀ reader : Extension.Reader, ∀ rest : Flow.Source,
      reader host (Reviewed.canonical input) =
        some (.accept ⟨(project p).machine,api,required⟩) →
      language env (Extension.applyTo reader rest) host request =
        some (input.settings host,.valid (meaning p api required)) := by
  obtain ⟨p,front,_⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨describes ok api required,p,front,?_⟩
  intro reader rest dispatch
  exact delivered entry (decided.mpr ⟨.accept ⟨(project p).machine,api,required⟩,
    dispatch,rfl⟩) rest

end Production.Standard.General.History.SourcePlace.Calls.Products
