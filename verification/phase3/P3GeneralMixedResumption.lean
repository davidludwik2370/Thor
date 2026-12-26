import P3GeneralMixedAttachments
import P3GeneralMixedJoinedSource

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

variable {p : Program} {s : Suspended} {serial : Nat} {h : Heap}
  {v : Datum} {e : Flow.Move (machine p)} {charges : Safety.BindingEvent}

-- Link the result rule back to an actual execution step. In particular
-- a malformed result cannot advance with an empty set of name charges.
def readyAt (p : Program) (h : Heap) (s : Suspended) (n : Nat) (v : Datum) :
    Flow.Config (machine p) :=
  (h,.active s ⟨.finish (.normal [v]),[],n⟩)

theorem resumes (step : Flow.Tried (machine p) (readyAt p h s serial v) e)
    (ok : names p (readyAt p h s serial v) e = some charges) :
    ∃ t, publish s [v] = some (t,charges) ∧
      e.after = (h,.caller t serial) ∧ e.access = none ∧ e.out = none := by
  change (publish s [v]).map Prod.snd = some charges at ok
  obtain ⟨⟨t,cs⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨i,tried⟩ := step
  change Flow.perform (machine p) _ (next p (.active s ⟨.finish (.normal [v]),[],serial⟩) i) = _ at tried
  simp [next,continuing,hit,Flow.perform] at tried
  cases tried
  exact ⟨t,hit,rfl,rfl,rfl⟩

theorem ownerInHistory {k script n r pos tail}
    (dest : s.pending = some (.owner k))
    (step : Flow.Tried (machine p) (readyAt p h s serial v) e)
    (ok : names p (readyAt p h s serial v) e = some charges)
    (hit : attempt p n script = some r) (paid : r.outstanding = [])
    (atStep : r.trace.events.drop pos =
      (row (routes p) (readyAt p h s serial v) e,charges)::tail) :
    ∃ a, location v = some a ∧ charges = [(k,a.allocation)] ∧
      Pure.Settlement.Fate (fun _ => False) (Production.origin a.allocation.base)
        (tail.map Prod.fst) := by
  obtain ⟨_,accepted,_⟩ := resumes step ok
  obtain ⟨a,loc,_,_,_,_,_,charge,_⟩ := received dest accepted
  exact ⟨a,loc,charge,settled hit paid atStep (by rw [charge]; exact List.mem_singleton_self _)⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
