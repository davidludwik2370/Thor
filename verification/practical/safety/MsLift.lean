import VtGuarantee
import MsChecked
import MsTable
import MsGrowth

namespace Practical.Memory.Lift
open PartC Production Production.Standard Flow Vetting
open Practical.Verdicts Practical.Cleanup Practical.Calls
set_option autoImplicit false

-- All routes inspect the same operation as the source. A read of a
-- particular entry can require other reads first (table, keys, parent).
-- These too are obligations of the evidence, even if no key matched.
variable {m : Machine} {q : Config m}
inductive Permit (q : Config m) : Move m → Prop where
  | simple {e} (k : Rights.Method) (notes : Rights.Notes) :
      e.access.all (Rights.check k notes q.1) → Permit q e
  | saved {e} (paths : List Inspect.Slice) (s : Inspect.Slice) :
      s ∈ paths → paths.all (Inspect.ok q.1) → e.access = some (Inspect.use s) → Permit q e
  | previous {e} {d : Machine} {here : Config d} {other : Move d} :
      q.1 = here.1 → Composition.same e other → Tried d here other →
      Composition.ProbeValid d here → Permit q e
  | call {e} {s cert k shape i} {here : Stack.Point} {other : Move Program.machine} :
      Checked.Family s cert k shape → Fresh i.heap → shape i.data →
      Image.validate i.heap i.data →
      Stack.Visit s (Stack.entry k (Entry.input i)) here →
      q.1 = here.1 → Composition.same e other → Tried Program.machine here other → Permit q e

theorem allows {e} (proof : Permit q e) : passes q.1 e.access := by
  cases proof with
  | simple k notes checked =>
    apply passesIff.mpr
    intro op hit
    rw [hit] at checked
    exact Rights.permittedAt checked
  | saved paths s inside all matchOp =>
    rw [matchOp]
    exact passesIff.mpr (by
      rintro _ x
      cases x
      exact Inspect.legal (List.all_eq_true.mp all _ inside))
  | previous before matchMove attempted verified =>
    rw [before,matchMove.2.1]
    exact Composition.permits verified attempted
  | call all fresh typed valid seen before matchMove attempted =>
    rw [before,matchMove.2.1]
    have permission := ((Checked.safety all fresh typed valid).1 _ seen).1.2.1
    exact passesIff.mpr (permission _ attempted).1

-- A returned reference must be backed by this exact invocation.
-- Continuation rows still have to establish their own accesses.
theorem returned {s cert k shape} {i : Entry.Instance} {trace out}
    (all : Checked.Family s cert k shape) (fresh : Fresh i.heap) (typed : shape i.data)
    (valid : Image.validate i.heap i.data)
    (ran : Stack.Returns s (Stack.entry k (Entry.input i)) trace out)
    {path r} (atResult : General.Safety.At out.caller out.results path r) :
    ∃ w, w.base = r ∧ i.heap.next ≤ w.base.generation ∧ Production.Authority.CanEnd out.caller w := by
  obtain ⟨_,_,_,_,yes⟩ := Stack.summary all.closed ran (all.admitted i fresh typed valid)
  exact Publication.releasable yes atResult

end Practical.Memory.Lift
