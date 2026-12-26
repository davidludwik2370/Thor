import P3Standard

/- An empty source edit transports observations and traces identically,
   even when the two operational state spaces differ. -/
namespace Production.Standard.Final.Audit
open PartC (Observation Site)
open Corrections
set_option autoImplicit false

private theorem unchanged (o : Observation) : rebase [] o = o := by
  cases o with
  | finite _ result _ => cases result <;> rfl
  | _ => rfl

private theorem traceId (trace : List Site) : trace.map (moved []) = trace := by
  induction trace with
  | nil => rfl
  | cons site tail ih => rw [List.map_cons,ih]; rfl

variable {b rep : Behavior}

theorem observations (h : Editing.Equivalent [] b rep) (i) (p : b.permits i) (o) :
    (rep.may i o ↔ b.may i o) ∧ (rep.must i o ↔ b.must i o) := by
  simpa only [unchanged,exists_eq_right] using h.2.2.2.1 i p o

theorem failures (h : Editing.Equivalent [] b rep) (trace) :
    Vetting.Failure rep.memory trace ↔ Vetting.Failure b.memory trace := by
  simpa only [traceId,exists_eq_right] using h.2.2.2.2.2 trace

theorem across {plan after} (h : Editing.Equivalent [] b rep)
    (changed : Editing.Equivalent plan rep after) : Editing.Equivalent plan b after := by
  obtain ⟨names,permits,host,runs,safe,bad⟩ := changed
  refine ⟨h.1.trans names,h.2.1.trans permits,h.2.2.1.trans host,?_,
    h.2.2.2.2.1.trans safe,?_⟩
  · intro i allowed o
    have may (q) := (observations h i allowed q).1
    have must (q) := (observations h i allowed q).2
    simpa only [may,must] using runs i (h.2.1 ▸ allowed) o
  · intro trace
    simpa only [failures h] using bad trace

theorem report {report n} (h : Editing.Equivalent [] b rep)
    (ok : Vetting.Sound rep.memory report n) : Vetting.Sound b.memory report n := by
  unfold Vetting.Sound at *
  simpa only [h.2.2.2.2.1,failures h] using ok

end Production.Standard.Final.Audit
