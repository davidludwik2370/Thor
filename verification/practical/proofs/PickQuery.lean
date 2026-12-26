import PickReject
import P3GeneralQueryProofs

namespace Practical.Pick
open PartC Production Production.Standard.General Spec Spec.Calculus Application
set_option autoImplicit false

theorem static_only {m c a i xs ts r}
    (checked : ApplicationAt m c (.query a) i xs ts r) :
    (∀ e store n, Control.Runs c.phase.context.project (r.produce e)
      store n [] (.normal []) store n) ∧ r.effects = [] ∧ r.compileTime = [] ∧
    r.access = [clear] ∧
    ∃ h t, Selection.selects a.selection h ∧ c.phase.context.program.head h.key = some h ∧
      a.atUse = i.site ∧ ts = [.typed t .typeArg] ∧ Application.query h.outputs = some t ∧
      ∀ k, Selection.selects a.selection k → Application.query k.outputs = some t := by
  cases checked with
  | query a h v gs xs t rule call ty =>
    obtain ⟨pos,_,_,_,_,_,_,_,_,_,_,chosen⟩ := call
    refine ⟨fun _ _ _ => Control.finish _ _ _,rfl,rfl,rfl,h,t,chosen.winner,
      chosen.target,pos,rfl,ty,?_⟩
    intro k pick
    obtain ⟨ys,full,eq⟩ := pick
    have same : h = k := List.singleton_inj.mp ((unique chosen.winner full).symm.trans eq)
    rwa [← same]

-- The surface query and the selected instantiation cannot diverge by
-- running a host expression or changing the order of a result pack.
open Reference.Surface
theorem surface {s : Scope} {ts q} (read : Query.inspect s ts = some q) (other) :
    Query.inspect {s with stagedValue := other} ts = some q ∧ q.results ≠ [] ∧
    ∃ scope call, Query.outputs scope call = some q.results ∧
      scope.pack call = some (Resolved.Formation.valueTypes (q.results.map Result.type)) := by
  refine ⟨(Query.noHostEvaluation _ _ _).trans read,?_⟩
  suffices origin : ∃ scope call, Query.outputs scope call = some q.results by
    obtain ⟨scope,call,ok⟩ := origin
    exact ⟨(Query.checkedPack ok).1,scope,call,ok,(Query.checkedPack ok).2⟩
  unfold Query.inspect at read
  simp only [bind,Option.bind_eq_some_iff,pure] at read
  obtain ⟨⟨_,_,_⟩,_,_,_,ok⟩ := read
  split at ok
  · simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨call,_,ok⟩ := ok
    repeat' first | contradiction | (obtain ⟨rs,found,rfl⟩ := ok; exact ⟨_,_,found⟩) |
      split at ok | simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
  · contradiction

end Practical.Pick

