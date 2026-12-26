import P3GeneralLoanDuration
import P3GeneralTraceBorrow

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
open PartC Lifetime Agreement
open Contracts (Kind Demand Promise Component Summary)
set_option autoImplicit false

-- Testing only the selected source misses earlier cleanup of another
-- possible source. Protect every advertised alternative until last use.
def supports (f : Agreement.Frame) (y : AccessPath) (choices : List Contracts.Component) :=
  f.inputs.any fun x => choices.contains x.component && fromInput x.path y

def safeguards (s : Contracts.Summary) (f : Agreement.Frame) (y : AccessPath)
    (choices : List Contracts.Component) :=
  s.demands.all fun d => !choices.contains d.input || f.inputs.all fun x =>
    x.component != d.input || duration x.path y (d.clause.kind == .exclusive) f.later

def outputOK (s : Contracts.Summary) (f : Agreement.Frame) (p : Contracts.Promise) (y : AccessPath) :=
  available f.after y && match p.origin with
    | .owned => false
    | .view choices => supports f y choices && safeguards s f y choices

theorem projection {f y choices} (ok : supports f y choices) : possible f choices y := by
  obtain ⟨x,mem,both⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true] at both
  exact ⟨x,mem,List.contains_iff_mem.mp both.1,subregion both.2⟩

theorem protectedSources {s f y choices} (ok : safeguards s f y choices)
    {d} (member : d ∈ s.demands) (choice : d.input ∈ choices) {x}
    (given : x ∈ f.inputs) (eq : x.component = d.input) :
    loan y (Agreement.conflict x.path y (d.clause.kind == .exclusive)) f.later := by
  have yes := List.all_eq_true.mp ok d member
  simp only [List.contains_iff_mem.mpr choice,Bool.not_true,Bool.false_or] at yes
  have bound := List.all_eq_true.mp yes x given
  simpa [eq,durationIff] using bound

theorem returned {s f p y} (ok : outputOK s f p y) : promised s f p y := by
  simp only [outputOK,Bool.and_eq_true] at ok
  obtain ⟨a,b⟩ := ok
  refine ⟨(live.mp a).1,(live.mp a).2,?_⟩
  cases origin : p.origin <;> rw [origin] at b <;> try contradiction
  simp only [Bool.and_eq_true] at b
  obtain ⟨one,every⟩ := b
  exact ⟨projection one,fun _ m c _ x e => protectedSources every m c x e⟩


end Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
