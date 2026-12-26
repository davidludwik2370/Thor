import P3GeneralContractProgram

namespace Production.Standard.General.Reference.Surface.Ownership
open PartC Contracts
set_option autoImplicit false

-- The access qualification is a restriction on what the selected
-- formal may do. It can never change the binder, destination, source
-- of a returned view or the condition under which an owner moves.
theorem permissionIdentity (h : Calls.Header) (d : Contracts.Demand) :
    (allowedDemand h d).input = d.input ∧
    (allowedDemand h d).destination = d.destination ∧
    (allowedDemand h d).clause.test = d.clause.test ∧
    (allowedDemand h d).clause.atClause = d.clause.atClause ∧
    (allowedDemand h d).clause.names = d.clause.names := by
  unfold allowedDemand
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem permissionLimit {h : Calls.Header} {d : Contracts.Demand} :
    allowedDemand h d ≠ d ↔ d.clause.kind = .write ∧
      ∃ x ∈ h.params, x.2.atName = d.input.binder ∧ x.2.permission = .readOnly := by
  simp only [allowedDemand, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  split
  · rename_i hit
    exact iff_of_true (fun e => by
      have k := congrArg (fun a : Contracts.Demand => a.clause.kind) e
      change Kind.read = d.clause.kind at k
      rw [hit.1] at k
      contradiction) hit
  · rename_i miss
    exact iff_of_false (fun e => e rfl) miss

theorem permissionPosition (h : Calls.Header) (s : Contracts.Summary) (i : Nat) :
    (permissions h s).returns = s.returns ∧
    (permissions h s).demands.length = s.demands.length ∧
    (permissions h s).demands[i]? = s.demands[i]?.map (allowedDemand h) := by
  simp [permissions]

theorem retainedLinear (h : Calls.Header) (d : Contracts.Demand)
    (linear : d.clause.kind.linear = true) : allowedDemand h d = d := by
  apply Decidable.byContradiction
  intro changed
  have k := (permissionLimit.mp changed).1
  rw [k] at linear
  contradiction

end Production.Standard.General.Reference.Surface.Ownership
