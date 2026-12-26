import RustEffectBinding
import RustCalls
import ArtifactCertificate

namespace Production.Standard.Final.Binding.CallEffects
open Boundary Boundary.Contracts Provision
open Independent.RustCalls
open PackageOps
set_option autoImplicit false

abbrev FilesAtStart := PartC.Tree → PartC.Attempt → PartC.Input → PartC.Tree

-- Partial law. The independent rules must justify both the body and
-- a finite call derivation. The observer and the physical build do not
-- choose the exit, the visible file view or the typed program.
structure Rule (catalog : Static.Origins) (files : FilesAtStart) (r : Rust.Primitives)
    (view : r.Body → Option Independent.RustStatic.Program) : Prop where
  typing : Static.Rule catalog r view
  calls : ∀ k c p b code, Static.derive catalog k c = some (.ok p) →
    r.typecheck k (.binary c) = some b → view b = some p → Exits p code →
    ∀ disk a x, Effects.Implements r k c b disk a x
      (Effects.terminal code) (⟨files disk a x,[]⟩ : Snapshot)

variable {catalog : Static.Origins} {files : FilesAtStart} {r : Rust.Primitives}
    {view : r.Body → Option Independent.RustStatic.Program}

theorem deliver (law : Rule catalog files r view) {k c p code}
    (fromSource : Static.derive catalog k c = some (.ok p))
    (finite : Exits p code) (disk a x) :
    ∃ out, RustOps.execution (Rust.language r) k c disk a x = some out ∧
      ∀ t, out.may t ↔ t = CargoPilot.statusTrace ⟨files disk a x,[]⟩ code := by
  obtain ⟨b,typed,read⟩ := law.typing k c _ fromSource
  have linked := law.calls k c p b code fromSource typed read finite disk a x
  rw [Effects.execution typed linked]
  exact Effects.terminalResult _ _

-- Replay is untrusted. The static checker fixes the job and full body,
-- and the independent call rule fixes the status. Cargo preparation
-- and all installation and library origin facts are still separate.
theorem certified (law : Rule catalog files r view) {m fs k c key p code depth}
    (prepared : Deployment.resolve (RustOps.prepare (Rust.language r)) k fs
      (Deployment.arguments m) = some c)
    (checkedBody : ArtifactCheck.verify catalog m fs k c ⟨key,.body p⟩ = true)
    (hint : (replay p depth main).bind status = some code) :
    RustOps.resolve (Rust.language r) k fs (Deployment.arguments m) = some c ∧
    ∀ disk a x, ∃ out, RustOps.execution (Rust.language r) k c disk a x = some out ∧
      ∀ t, out.may t ↔ t = CargoPilot.statusTrace ⟨files disk a x,[]⟩ code := by
  have resolution := ArtifactCheck.useEvidence catalog r view law.typing _ _ _ _ _ prepared checkedBody
  exact ⟨resolution.1,deliver law ((ArtifactCheck.exactCheck ..).mp checkedBody).2
    (checked.mpr ⟨depth,hint⟩)⟩

-- A consistency witness only. Unsupported code and build scripts
-- do not acquire semantics through the finite call rule.
def exampleMachine (catalog : Static.Origins) (files : FilesAtStart) : Rust.Primitives where
  Body := Independent.RustStatic.Program
  Registers := Snapshot
  typecheck := (Static.staticOnly catalog).typecheck
  script _ w := ⟨w.files,[]⟩
  enter _ _ disk a x := ⟨files disk a x,[]⟩
  snapshot := id
  instruction p _ op := ∃ n : Nat, Exits p n ∧ op = .exit n
  obligatory _ _ _ := True
  cargo _ _ _ := none

theorem consistent (catalog : Static.Origins) (files : FilesAtStart) :
    Rule catalog files (exampleMachine catalog files) some := by
  refine ⟨Static.consistent catalog,?_⟩
  intro k c p b code _ _ seen finite disk a x
  change some b = some p at seen
  cases seen
  refine ⟨Eq,⟨?_,?_,?_,?_⟩,rfl⟩
  · exact fun _ _ eq => eq
  · intro q s _ op step
    change RustOps.Step.exit code = op at step
    subst op
    exact ⟨.exit code,⟨code,finite,rfl⟩,rfl⟩
  · intro q s _ op step
    obtain ⟨i,⟨n,other,rfl⟩,rfl⟩ := step
    rw [oneExit other finite]
    rfl
  · intros; exact Iff.rfl

end Production.Standard.Final.Binding.CallEffects
