import RustStaticEntry

/- The physical implementation includes its files, images and all
   calls and transitions. Keep that same implementation, not just
   the result of a sample run, while varying an unspecified judgment. -/
namespace Production.Standard.Final.Binding.ArtifactReview
open Boundary Boundary.Contracts Provision PackageOps
open ScriptRule (restrictTo)
set_option autoImplicit false

noncomputable abbrev spec (host : Provisioning) (rust : Rust.Primitives) (odin : Odin.Primitives)
    (mode : Deployment.Recipe) :=
  specifications (documented ⟨host,rust,odin⟩) mode

-- A sufficient condition for preserving all six physical provider laws.
-- The same provider can truthfully return a built image even when no
-- source judgment demands one. There is no converse to the Cargo law.
theorem transfer (h : Provisioning) (r s : Rust.Primitives) (o : Odin.Primitives)
    (m : Deployment.Recipe) (w : World)
    (old : Laws (spec h r o m) w)
    (less : ∀ k fs args c, (spec h s o m).resolve k fs args = some c →
      (spec h r o m).resolve k fs args = some c)
    (agree : ∀ k fs args c, (spec h s o m).resolve k fs args = some c →
      ∀ a x t, (spec h s o m).rust k c fs a x = some t →
        (spec h r o m).rust k c fs a x = some t) :
    Laws (spec h s o m) w := by
  refine ⟨old.installation,old.inherited,?_,old.loader,?_,old.odin⟩
  · intro k fs args c ok
    exact old.cargo k fs args c (less k fs args c ok)
  · intro a fs args c img x t k ok runs found
    exact old.rust a fs args c img x t (less k fs args c ok)
      (agree k fs args c ok a x t runs) found

def kept (keep : Kit → Crate → Bool) (k : Kit) (c : Crate) :=
  c.flags.length ≤ 1 ∨ keep k c = true

theorem selection (h : Provisioning) (ops : PackageOps.Operations) (o : Odin.Primitives)
    (m : Deployment.Recipe) (keep : Kit → Crate → Bool) (k fs args c) :
    (spec h (PackageOps.project (restrictTo ops keep)) o m).resolve k fs args = some c ↔
      (spec h (PackageOps.project ops) o m).resolve k fs args = some c ∧ kept keep k c := by
  simp only [spec,specifications,documented]
  split
  · have same := funext fun kit => funext (ScriptRule.samePreparationFor ops keep kit)
    unfold RustOps.resolve
    rw [same]
    cases Deployment.resolve (RustOps.prepare (Rust.language (PackageOps.project ops))) k fs args with
    | none => simp
    | some u =>
      cases check : ops.base.typecheck k (.binary u) <;>
        by_cases big : u.flags.length > 1 <;> cases yes : keep k u <;>
        simp [RustOps.accepted,Rust.language,Rust.elaborate,PackageOps.project,restrictTo,check,big,yes]
      all_goals rintro rfl; simp [kept,yes] <;> omega
  · simp

theorem staticProvider (h : Provisioning) (ops : PackageOps.Operations) (o : Odin.Primitives)
    (m : Deployment.Recipe) (keep : Kit → Crate → Bool) (w : World)
    (old : Laws (spec h (PackageOps.project ops) o m) w) :
    Laws (spec h (PackageOps.project (restrictTo ops keep)) o m) w := by
  apply transfer _ _ _ _ _ _ old
  · exact fun k fs args c hit => ((selection ..).mp hit).1
  intro k fs args c hit a x t runs
  have allowed := ((selection ..).mp hit).2
  have eq : RustOps.execution (Rust.language (PackageOps.project (restrictTo ops keep))) k c fs a x =
      RustOps.execution (Rust.language (PackageOps.project ops)) k c fs a x := by
    unfold kept at allowed
    rcases allowed with small | keepIt
    · simp only [RustOps.execution,Rust.language,Rust.elaborate,PackageOps.project,restrictTo,
        ite_eq_right (Nat.not_lt.mpr small)]
      cases ops.base.typecheck k (.binary c) <;> rfl
    · simp only [RustOps.execution,Rust.language,Rust.elaborate,PackageOps.project,restrictTo,keepIt,
        ite_true,ite_self]
      cases ops.base.typecheck k (.binary c) <;> rfl
  change RustOps.execution (Rust.language (PackageOps.project (restrictTo ops keep))) k c fs a x = some t at runs
  rw [eq] at runs
  exact runs

-- Even complete physical evidence held fixed cannot supply the
-- missing typing derivation. Preserve all answers of the static pilot.
theorem staticGap (h : Provisioning) (ops : PackageOps.Operations) (o : Odin.Primitives)
    (m : Deployment.Recipe) (w : World) (sources : Static.Origins)
    (view : ops.base.Body → Option Independent.RustStatic.Program)
    (law : Static.Rule sources ops.base view)
    (old : Laws (spec h (PackageOps.project ops) o m) w)
    (k fs args c) (hit : (spec h (PackageOps.project ops) o m).resolve k fs args = some c)
    (large : c.flags.length > 1) (missing : Static.derive sources k c = none) :
    let limited := restrictTo ops (Static.covered sources)
    Static.Rule sources limited.base view ∧
    Laws (spec h (PackageOps.project limited) o m) w ∧
    (∃ image, w.cargo k fs args = some image) ∧
    (spec h (PackageOps.project limited) o m).resolve k fs args = none := by
  refine ⟨Static.preservesStatic sources ops view law,staticProvider _ _ _ _ _ _ old,
    old.cargo _ _ _ _ hit,?_⟩
  cases hx : (spec h (PackageOps.project (restrictTo ops (Static.covered sources))) o m).resolve k fs args with
  | none => rfl
  | some u =>
    obtain ⟨prev,allowed⟩ := (selection ..).mp hx
    rw [hit] at prev
    cases prev
    simp [kept,Static.covered,missing] at allowed
    omega

end Production.Standard.Final.Binding.ArtifactReview
