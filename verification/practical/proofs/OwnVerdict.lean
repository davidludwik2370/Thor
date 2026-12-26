import OwnSource

namespace Practical.Own.Source
open PartC Production Production.Standard.General.Lifetime
set_option autoImplicit false

-- Turn the join and loop witness into a read of a concrete, bounded
-- projection. The representation at the access is an explicit obligation.
theorem walk_read {body : Body Path} {check : Body Facts} {issue split}
    {target n i x visited result y h o a b start bytes}
    (step : Simulates Represents body check)
    (path : Walk target body n i x visited result) (first : Covers y x)
    (bind : Binding h result.state o a) (pass : Forward a b)
    (fits : start + bytes ≤ b.allocation.size)
    (ok : (collect issue split (scan target check (widen issue) n i y).exits
      result.key).all (fun f => f.permits o)) :
    b.read h start bytes := by
  have pathOk := checked_walk (issue := issue) (split := split) step path first _ rfl
  exact (callback_read bind ⟨pathOk.2,ok⟩ pass fits).1

-- An independent certificate for each attempted operation. There is no
-- catch-all rule for unsupported or unresolved operations.
inductive Checked (h : Heap) : Vetting.Access → Prop where
  | direct {p o a slots i n} : Binding h p o a → Authorizes slots p o →
      i+n ≤ a.allocation.size → Checked h (.read a.allocation i n)
  | callback {p o a b slots i n} : Binding h p o a → Authorizes slots p o →
      Forward a b → i+n ≤ b.allocation.size → Checked h (.read b.allocation i n)
  | write {p o a slots i n} : Binding h p o a → Authorizes slots p o →
      i+n ≤ a.allocation.size → a.allocation.mutable → Checked h (.write a.allocation i n)
  | finish {p o a op} {slots : Slots Facts} : Binding h p o a → Layout h p a →
      slots.holds (fun f => Covers f p) → slots.all (fun f => f.whole o) →
      (op = .release a.allocation ∨ op = .transfer a.allocation ∨ op = .relocate a.allocation) →
      Checked h op
  | target (site) : Checked h (.indirect (some site))

theorem checked_legal {h op} (ok : Checked h op) : Vetting.legal h op := by
  cases ok with
  | direct b a fits => exact (selected_read b a fits).2
  | callback b a pass fits => exact (callback_read b a pass fits).1.2
  | write b a fits yes => exact ⟨yes,(selected_read b a fits).2⟩
  | finish b l w ok kind =>
    have endOk := (whole_end b l w ok).2
    rcases kind with rfl | rfl | rfl <;> exact endOk
  | target => rfl

theorem safe_report {s : Vetting.Source} {r : Native.Report} {inv : s.State → Prop}
    (verdict : r.verdict = .safe) (trace : r.trace = []) (gaps : r.gaps = 0)
    (inhabited : ∃ q, s.initial q)
    (initial : ∀ q, s.initial q → inv q)
    (advance : ∀ q, inv q → ∀ site op q', s.step q site op q' →
      (∀ a, op = some a → Checked (s.heap q) a) ∧ inv q') :
    Vetting.Sound s r 0 := by
  unfold Vetting.Sound
  rw [verdict]
  refine ⟨rfl,trace,gaps,Vetting.byInvariant (inv := inv) ⟨inhabited,initial,?_⟩⟩
  intro q ready site op q' step
  obtain ⟨proof,next⟩ := advance _ ready _ _ _ step
  exact ⟨fun a same => checked_legal (proof a same),next⟩

-- Failure requires an actual reachable operation and the exact final site.
-- Expiring a ticket alone supplies no physical failure witness.
theorem failed_report {s : Vetting.Source} {r : Native.Report}
    {q q' trace site a b i n h} (verdict : r.verdict = .unsafeCode)
    (location : r.trace = trace ++ [site])
    (shown : Vetting.Shown s q trace)
    (pass : Forward a b) (fresh : Fresh h)
    (done : Production.Authority.End h a.allocation (s.heap q))
    (step : s.step q (some site) (some (.read b.allocation i n)) q') :
    Vetting.Sound s r 3 := by
  unfold Vetting.Sound
  rw [verdict,location]
  exact ⟨rfl,Vetting.shownFailure shown step trivial (revoked_read pass fresh done i n)⟩

end Practical.Own.Source
