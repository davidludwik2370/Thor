import P3GeneralRowAgreement
import P3GeneralContractAgreement

namespace Production.Standard.General.Reference.Surface.Ownership.Batch
open PartC Control Resolved.Core Contracts Contracts.Rows
set_option autoImplicit false

theorem inhabited {h p} (parsed : helper h = some p)
    (clean : Contracts.Rows.audit p = some []) :
    p.obligations ≠ [] ∧ ∃ paths, exits p = some paths ∧ paths ≠ [] := by
  constructor
  · unfold helper at parsed
    iterate 3 obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨_,valid,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    cases parsed
    simp [guard,failure] at valid
    exact valid.1
  · unfold Contracts.Rows.audit at clean
    obtain ⟨paths,ran,_⟩ := Option.bind_eq_some_iff.mp clean
    refine ⟨paths,ran,?_⟩
    unfold exits at ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,ok,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    simp [guard,failure] at ok
    exact ok.1

-- Every source declaration on this route gets a real check. The
-- entry point's caller analysis retains pending-exit obligations.
-- For each helper, connect the annotation and exact input sites to
-- all of its possible exits and the corresponding owners in a live
-- table. This postcondition is per input, not a commutation claim
-- for multiple overlapping tables.
theorem sourceEffects {host input ds root raw hs k h a}
    (ok : elaborate host input = some (ds,root))
    (headers : table host input = some raw)
    (chosen : callingConvention host.host raw = some hs)
    (sel : selected hs = true)
    (member : (k,h) ∈ hs) (other : k ≠ "main")
    (attr : h.contract = some a) :
    ∃ u frames p s paths, project hs ds = some u ∧
      checkedCaller u.root u.helpers = .ok frames ∧ frames ≠ [] ∧
      (∀ t ∈ frames, t.pending = []) ∧ (k,p) ∈ u.helpers ∧
      environment h = some p.env ∧
      Contracts.resolve ⟨p.env.storage,[],p.env.returning⟩ a.terms = some s ∧
      p.obligations = s.demands ∧ s.demands ≠ [] ∧
      Contracts.Rows.body h.weight p.env (lines h.body) = some p.code ∧
      exits p = some paths ∧ paths ≠ [] ∧
      ∀ d ∈ s.demands, ∀ x ∈ paths, ∀ heap outer rows,
        Nested.owners heap outer = some rows →
        let final := applyTable heap outer rows (x.actions d.input.binder)
        (cleanupPlan x d.input.binder outer rows).map Prod.snd = releases d x outer rows ∧
        ∀ r, live final.shared r ↔ live heap.shared r ∧
          ∀ item ∈ releases d x outer rows, ¬sameAllocation item.base r := by
  have need : required hs = true :=
    List.any_eq_true.mpr ⟨(k,h),member,by simp [attr]⟩
  have good := fromSource ok headers chosen need sel
  obtain ⟨u,frames,projected,clean,called,nonempty,settled⟩ := verified good
  obtain ⟨p,present,read⟩ := sourced projected member other
  have audited := clean (k,p) present
  obtain ⟨dsome,paths,ran,psome⟩ := inhabited read audited
  obtain ⟨annotation,s,got,env,spec,bound,code,modes⟩ := declaration read
  rw [attr] at got
  cases got
  refine ⟨u,frames,p,s,paths,projected,called,nonempty,settled,present,
    env,spec,bound.symm,by rw [bound]; exact dsome,code,ran,psome,?_⟩
  intro d m x hit heap outer rows seen
  rw [bound] at m
  exact surviving (p := p) (x := x) (d := d) ⟨audited,m,paths,ran,hit⟩
    (modes d m).2.1 (modes d m).2.2 seen

end Production.Standard.General.Reference.Surface.Ownership.Batch
