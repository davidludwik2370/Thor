import RustStaticReview

namespace Production.Standard.Final.Binding.PackageOps.Static
open Boundary Boundary.Contracts Provision
open Independent.Cargo.Inputs (Plan)
open ScriptRule (restrictTo)
set_option autoImplicit false

-- Allow precisely the multi-argument crates for which the new static
-- rule derives a positive result. All old script and single-option laws
-- survive by sameScriptFor, samePreparationFor and preservesPilotFor.
def covered (sources : Origins) (k : Kit) (c : Crate) : Bool :=
  ((derive sources k c).bind Except.toOption).isSome

theorem preservesStatic (sources : Origins) (ops : Operations)
    (view : ops.base.Body → Option Independent.RustStatic.Program) (law : Rule sources ops.base view) :
    Rule sources (restrictTo ops (covered sources)).base view := by
  intro k c r derived
  have same := law k c r derived
  cases r with
  | error e =>
    change ops.base.typecheck k (.binary c) = none at same
    simp [restrictTo,same]
  | ok prog =>
    have active : covered sources k c = true := by
      simp [covered,derived,Except.toOption]
    simpa [restrictTo,active] using same

-- Applies also to future extensions: any family of conditions that can
-- leave an actual multi-option application unanswered must account for
-- the corresponding refusal. Production liveness is owed for every
-- recipe, even if there exists a different model in which the crate builds.
theorem requiredProgram (sources : Origins) (host : Provisioning) (ops : Operations)
    (odin : Odin.Primitives) (mode : Deployment.Recipe)
    (w : Deployment.Workspace) (p : Plan)
    (ws : Deployment.workspace (encode Revision.sources) (Deployment.arguments mode) = some w)
    (chosen : inputs (kit host.baseline) (ops.abi (kit host.baseline)) w = some p)
    (proofs : ∃ o, Duties ⟨host,project (restrictTo ops (covered sources)),odin⟩ o) :
    ∃ c code, c.root = "rust/src/main.rs" ∧
      RustOps.resolve (Rust.language (project ops)) (kit host.baseline)
        (encode Revision.sources) (Deployment.arguments mode) = some c ∧
      derive sources (kit host.baseline) c = some (.ok code) := by
  obtain ⟨c,entry,hit,ok⟩ := ScriptRule.requiredSelection host ops odin (covered sources)
    mode w p ws chosen proofs
  have original : RustOps.resolve (Rust.language (project ops)) (kit host.baseline)
      (encode Revision.sources) (Deployment.arguments mode) = some c := by
    simp only [RustOps.resolve,Deployment.resolve,ScriptRule.samePreparationFor,
      Option.bind_eq_bind,Option.bind_eq_some_iff] at hit ⊢
    obtain ⟨x,delivered,result⟩ := hit
    have eq : x = c := by
      unfold RustOps.accepted at result
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at result
      exact result.choose_spec.2
    subst x
    refine ⟨c,delivered,?_⟩
    cases t : ops.base.typecheck (kit host.baseline) (.binary c) <;>
      simp [RustOps.accepted,Rust.language,Rust.elaborate,project,restrictTo,ok,t] at result ⊢
  unfold covered at ok
  cases h : derive sources (kit host.baseline) c with
  | none => simp [h] at ok
  | some r =>
    cases r with
    | error e => simp [h,Except.toOption] at ok
    | ok prog => exact ⟨c,prog,entry,original,h⟩

end Production.Standard.Final.Binding.PackageOps.Static
