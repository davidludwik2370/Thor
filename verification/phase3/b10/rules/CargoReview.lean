import CargoOperations
import ProofHandoff

namespace Production.Standard.Final.Binding.PackageOps
open Boundary Boundary.Contracts Provision
open Independent.Cargo.Inputs
set_option autoImplicit false

-- Specialize the audited handoff with structured package operations.
-- This implication does not assert that those operations are sufficient.
theorem required (host : Provisioning) (ops : Operations) (odin : Odin.Primitives)
    (proofs : ∃ o, Duties ⟨host,project ops,odin⟩ o)
    (mode : Deployment.Recipe) (w : Deployment.Workspace)
    (ws : Deployment.workspace (encode Revision.sources) (Deployment.arguments mode) = some w)
    (p : Plan) (chosen : inputs (kit host.baseline) (ops.abi (kit host.baseline)) w = some p) :
    p.binary = "rust/src/main.rs" ∧
    ∃ u, computes ops (kit host.baseline) w p u ∧ completed ops (kit host.baseline) w p u := by
  let e : Imports := ⟨host,project ops,odin⟩
  obtain ⟨_,all⟩ := (exactSlots e).mp proofs
  obtain ⟨live,rest⟩ := all mode
  obtain ⟨world,laws⟩ := live.consistent
  obtain ⟨c,_,res,_⟩ := (rest world laws).1.built _ (.inl rfl)
  have hit := res.1
  change Deployment.issue mode (specifications (documented e) mode).resolve
    (kit host.baseline) (encode Revision.sources) Native.buildArgs = some c at hit
  simp only [Deployment.issue,specifications,documented] at hit
  split at hit
  · split at hit
    · obtain ⟨entry,u,ok,_⟩ := application ops _ _ _ w p ws chosen c hit
      exact ⟨entry.symm.trans res.2.1,u,ok,prepared ops _ w p chosen u
        ((preparation ops _ w p chosen u).mpr ok)⟩
    · contradiction
  · contradiction

end Production.Standard.Final.Binding.PackageOps
