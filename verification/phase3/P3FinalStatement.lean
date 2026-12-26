import P3RevisionLink
import P3RustOperations
import P3OdinOperations

namespace Production.Standard.Final
open Boundary Boundary.Contracts Boundary.Correspondence
set_option autoImplicit false

-- These inputs describe the external standard, before choosing the
-- observer or a production implementation. They are not proof witnesses.
structure ReferenceRules where
  deployment : Deployment.Installation
  rust : RustOps.Language
  odin : OdinOps.Language

-- For a given release recipe, the external obligations concern the
-- real arguments. A provider need not also offer the other recipes.
noncomputable def specifications (r : ReferenceRules) (mode : Deployment.Recipe) :
    Boundary.Contracts.Specification where
  site := Deployment.site r.deployment
  native := r.odin.native
  resolve k files args :=
    if args == Deployment.arguments mode then RustOps.resolve r.rust k files args else none
  rust := RustOps.execution r.rust
  odin := OdinOps.read r.odin

-- The older workbench uses a fixed logical request for the compiler.
-- Reindex both lookups, never the files, executable bytes or process.
-- Each mode gets the same set of obligations, with a common observer.
def ProductionStatement (r : ReferenceRules) : Prop :=
  ∃ o : Observer, ∀ mode : Deployment.Recipe,
    let s := specifications r mode
    Under s fun w =>
      let spec := {s with resolve := Deployment.issue mode s.resolve}
      let physical := {w with cargo := Deployment.issue mode w.cargo}
      Link spec o physical ∧ OrdinaryDomain spec physical ∧
        Claim (reviewedSource spec.native) (endpoint physical o)

end Production.Standard.Final
