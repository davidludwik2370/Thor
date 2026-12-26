import P3GeneralTraceDuties

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime General.Reference.Surface.Ownership
set_option autoImplicit false

-- The temporary is consumed immediately and carries no cleanup
-- authority. Both procedures with a declared contract and unannotated
-- callers use the same permission table.
theorem lockedOperand {names h d spec} (hit : projectBody names h d = some spec) :
    spec.func.slices.lookup readOnlyOperand = some [readOnlyOperand] := by
  unfold projectBody at hit
  obtain ⟨head,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨code,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  cases c : h.contract with
  | none =>
    simp only [c] at hit
    cases hit
    simp
  | some a =>
    simp only [c] at hit
    obtain ⟨summary,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    simp

theorem retainedOperand (f : Contracts.Spec) (prior : Contracts.Frame)
    (r : Contracts.Reference)
    (locked : f.func.slices.lookup readOnlyOperand = some [readOnlyOperand]) :
    let next := Contracts.record f prior readOnlyOperand (.header r)
    next.stack = prior.stack ∧ next.cells.lookup readOnlyOperand =
      some (.header {r with writable := false}) ∧ next.debts = prior.debts ∧
      next.ended = prior.ended ∧ next.loans = prior.loans := by
  simp [Contracts.record,Contracts.Frame.set,locked]

theorem projection (p : Site) (args : General.Reference.Surface.Ownership.Steps) :
    afterArgs p .protect 1 args =
      some (args ++ [.view p,.bind p readOnlyOperand,.read p readOnlyOperand]) ∧
    afterArgs p .protect 0 args = none ∧ afterArgs p .protect 2 args = none := by
  exact ⟨rfl,rfl,rfl⟩

-- Forming a view must lose the right to free the argument. An
-- existing loan, including its source identities, stays attached.
theorem previousLoan (p : Site) {site} (r : Contracts.Reference)
    (s : Contracts.Frame) (live : r.loan = some site) (present : r.roots ≠ []) :
    s.derive r p = .ok (s.push (.header {r with use := p,whole := false,loan := some site})) := by
  simp [Contracts.Frame.derive,Contracts.require,live,present]
  rfl

end Production.Standard.General.History.SourcePlace.Calls.Replay
