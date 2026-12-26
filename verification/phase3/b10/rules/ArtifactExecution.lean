import ArtifactScope

namespace Production.Standard.Final.Binding.ArtifactReview
open Boundary Boundary.Contracts Provision PackageOps
set_option autoImplicit false

-- An alternative interpretation for the independence test. Keep the
-- exact original typed body, refuse to step on selected applications.
-- The marker is fixed before seeing any runtime inputs.
def withhold (r : Rust.Primitives) (stop : Crate → Bool) : Rust.Primitives where
  Body := Bool × r.Body
  Registers := r.Registers
  typecheck k unit := (r.typecheck k unit).map fun b =>
    (match unit with | .script _ => false | .binary c => stop c, b)
  script b := r.script b.2
  enter b := r.enter b.2
  snapshot := r.snapshot
  instruction b := if b.1 then (fun _ _ => False) else r.instruction b.2
  obligatory b := r.obligatory b.2
  cargo := r.cargo

theorem typed (r : Rust.Primitives) (stop : Crate → Bool) (k u) :
    ((withhold r stop).typecheck k u).map Prod.snd = r.typecheck k u := by
  simp only [withhold]
  cases r.typecheck k u <;> rfl

theorem static (r : Rust.Primitives) (stop : Crate → Bool) (sources : Static.Origins)
    (view : r.Body → Option Independent.RustStatic.Program)
    (law : Static.Rule sources r view) :
    Static.Rule sources (withhold r stop) (fun b => view b.2) := by
  intro k c result seen
  have orig := law k c result seen
  cases result with
  | error e =>
    change r.typecheck k (.binary c) = none at orig
    simp [withhold,orig]
  | ok prog =>
    obtain ⟨b,read,out⟩ := orig
    exact ⟨(stop c,b),by simp [withhold,read],out⟩

theorem samePreparation (r : Rust.Primitives) (stop : Crate → Bool) :
    RustOps.prepare (Rust.language (withhold r stop)) = RustOps.prepare (Rust.language r) := by
  funext k w
  simp only [RustOps.prepare,Rust.language,Rust.elaborate,withhold]
  cases r.typecheck k (.script w) <;> rfl

theorem sameSelection (h : Provisioning) (r : Rust.Primitives) (o : Odin.Primitives)
    (m : Deployment.Recipe) (stop : Crate → Bool) :
    (spec h (withhold r stop) o m).resolve = (spec h r o m).resolve := by
  funext k fs args
  simp only [spec,specifications,documented]
  split
  · unfold RustOps.resolve
    rw [samePreparation]
    cases Deployment.resolve (RustOps.prepare (Rust.language r)) k fs args with
    | none => rfl
    | some c =>
      simp only [Option.bind_eq_bind,Option.bind_some,RustOps.accepted,Rust.language,Rust.elaborate,withhold]
      cases r.typecheck k (.binary c) <;> rfl
  · rfl

theorem sameExecution (r : Rust.Primitives) (stop : Crate → Bool) (k c fs a x)
    (kept : stop c = false) :
    RustOps.execution (Rust.language (withhold r stop)) k c fs a x =
      RustOps.execution (Rust.language r) k c fs a x := by
  simp only [RustOps.execution,Rust.language,Rust.elaborate,withhold,kept]
  cases r.typecheck k (.binary c) <;> rfl

theorem noExecution (r : Rust.Primitives) (stop : Crate → Bool) (k c fs a x)
    (blocked : stop c = true) :
    RustOps.execution (Rust.language (withhold r stop)) k c fs a x = none := by
  unfold RustOps.execution
  cases check : r.typecheck k (.binary c) with
  | none => simp [Rust.language,Rust.elaborate,withhold,check]
  | some b =>
    let obj : Rust.Typed (withhold r stop) := ⟨k,.binary c,(true,b)⟩
    have accepted : (Rust.language (withhold r stop)).elaborate k (.binary c) = some obj := by
      simp [obj,Rust.language,Rust.elaborate,withhold,check,blocked]
    have bad (s : r.Registers) : ¬ (Rust.machine (withhold r stop) obj).Defined s := by
      intro defined
      obtain ⟨_,_,no,_⟩ := (defined s .initial).1
      exact no
    rw [accepted]
    exact dite_eq_right (fun hx => bad (r.enter b c fs a x) hx.1)

end Production.Standard.Final.Binding.ArtifactReview
