import RustBuildBoundary
import CargoReview
import CargoBinding

namespace Production.Standard.Final.Binding.PackageOps.ScriptRule
open Boundary Boundary.Contracts Provision
open Independent.Cargo.Inputs (Plan)
open Independent.BuildScript (Script)
set_option autoImplicit false

-- No premise that a script typechecks or has a successful outcome.
-- The production obligations would have to establish both for every recipe.
theorem necessary (host : Provisioning) (ops : Operations) (odin : Odin.Primitives)
    (proofs : ∃ o, Duties ⟨host,project ops,odin⟩ o)
    (mode : Deployment.Recipe) (w : Deployment.Workspace)
    (ws : Deployment.workspace (encode Revision.sources) (Deployment.arguments mode) = some w)
    (p : Plan) (chosen : inputs (kit host.baseline) (ops.abi (kit host.baseline)) w = some p)
    (s : Script) (allowed : Services → Prop)
    (law : ∀ b, ops.elaborateScript (kit host.baseline) w p = some b →
      Matches ops (kit host.baseline) w p b s allowed) :
    ∃ b u, ops.elaborateScript (kit host.baseline) w p = some b ∧
      total (machine ops (kit host.baseline) w b) (ops.base.script b w) ∧
      allResults ops (kit host.baseline) w p s allowed u := by
  obtain ⟨_,u,compute,_⟩ := required host ops odin proofs mode w ws p chosen
  have yes := (preparation _ _ _ _ chosen u).mpr compute
  obtain ⟨b,typed,_⟩ := compute
  exact ⟨b,u,typed,(preparationIff _ _ _ _ chosen b typed s allowed (law b typed) u).mp yes⟩

-- Restrict only application elaboration. Every observation and even
-- every machine transition for every build script remains available.
def restrictTo (ops : Operations) (keep : Kit → Crate → Bool) : Operations := {ops with
  base := {ops.base with typecheck := fun k unit =>
    match unit with
    | .script _ => ops.base.typecheck k unit
    | .binary c => if c.flags.length > 1 then
        if keep k c then ops.base.typecheck k unit else none
      else ops.base.typecheck k unit}}

theorem sameScriptFor (ops : Operations) (keep : Kit → Crate → Bool) (k : Kit) (w : Deployment.Workspace)
    (p : Plan) (b : ops.base.Body) (s : Script) (allowed : Services → Prop) :
    Matches (restrictTo ops keep) k w p b s allowed ↔ Matches ops k w p b s allowed := by
  constructor <;> intro h <;> exact ⟨h.source,h.covers,h.agree⟩

theorem samePreparationFor (ops : Operations) (keep : Kit → Crate → Bool) (k : Kit) (w : Deployment.Workspace) :
    RustOps.prepare (Rust.language (project (restrictTo ops keep))) k w =
    RustOps.prepare (Rust.language (project ops)) k w := by
  simp only [RustOps.prepare,Rust.language,Rust.elaborate,project,restrictTo]
  cases inputs k (ops.abi k) w with
  | none => cases ops.base.typecheck k (.script w) <;> rfl
  | some p =>
    simp only
    cases ops.elaborateScript k w p <;> rfl

private theorem singleton (c : Crate) (v : Independent.Cargo.Verdict)
    (h : CargoPilot.judgment c = some v) : c.flags.length ≤ 1 := by
  by_cases small : c.flags.length ≤ 1
  · exact small
  have no (ed : String) : (c.flags == ["--edition=" ++ ed]) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    apply small
    rw [eq_of_beq yes]
    simp
  simp [CargoPilot.judgment,no,guard,show (failure : Option Unit) = none from rfl] at h

theorem preservesPilotFor (ops : Operations) (keep : Kit → Crate → Bool) (h : CargoPilot.Rule (project ops)) :
    CargoPilot.Rule (project (restrictTo ops keep)) := by
  have same (k : Kit) (c : Crate) (short : c.flags.length ≤ 1) :
      RustOps.accepted (Rust.language (project (restrictTo ops keep))) k c =
      RustOps.accepted (Rust.language (project ops)) k c := by
    simp only [RustOps.accepted,Rust.language,Rust.elaborate,project,restrictTo,
      ite_eq_right (Nat.not_lt.mpr short)]
    cases ops.base.typecheck k (.binary c) <;> rfl
  refine ⟨?_,?_,?_⟩
  · intro k w u simple
    rw [samePreparationFor]
    exact h.script k w u simple
  · intro k c yes
    have short := singleton _ _ yes
    rw [same k c short]
    exact ⟨(h.unit k c yes).1,by
      intro disk a x
      have eq : RustOps.execution (Rust.language (project (restrictTo ops keep))) k c disk a x =
          RustOps.execution (Rust.language (project ops)) k c disk a x := by
        simp only [RustOps.execution,Rust.language,Rust.elaborate,project,restrictTo,
          ite_eq_right (Nat.not_lt.mpr short)]
        cases ops.base.typecheck k (.binary c) <;> rfl
      rw [eq]
      exact (h.unit k c yes).2 disk a x⟩
  · intro k c yes
    rw [same k c (singleton _ _ yes)]
    exact h.invalid k c yes

-- The proof-only criterion forces coverage of the actual crate under
-- each recipe. This applies to any partial rule whose unclassified
-- applications can be refused without violating the independent laws.
theorem requiredSelection (host : Provisioning) (ops : Operations) (odin : Odin.Primitives)
    (keep : Kit → Crate → Bool) (mode : Deployment.Recipe)
    (w : Deployment.Workspace) (p : Plan)
    (ws : Deployment.workspace (encode Revision.sources) (Deployment.arguments mode) = some w)
    (chosen : inputs (kit host.baseline) (ops.abi (kit host.baseline)) w = some p)
    (proofs : ∃ o, Duties ⟨host,project (restrictTo ops keep),odin⟩ o) :
    ∃ c, c.root = "rust/src/main.rs" ∧
      RustOps.resolve (Rust.language (project (restrictTo ops keep))) (kit host.baseline)
        (encode Revision.sources) (Deployment.arguments mode) = some c ∧
      keep (kit host.baseline) c = true := by
  let bad := restrictTo ops keep
  let e : Imports := ⟨host,project bad,odin⟩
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
    · obtain ⟨_,u,ok,_,flags,_,typed⟩ := application bad _ _ _ w p ws chosen c hit
      obtain ⟨_,_,_,_,_,_,_,_,_,out⟩ := prepared bad _ w p chosen u
        ((preparation bad _ w p chosen u).mpr ok)
      have large : c.flags.length > 1 := by
        rw [flags,out]
        simp [Independent.Cargo.Inputs.compileFlags]
      refine ⟨c,res.2.1,hit,?_⟩
      apply Classical.byContradiction
      intro h
      simp [bad,restrictTo,large,h] at typed
    · cases hit
  · cases hit

def changeApplication (ops : Operations) := restrictTo ops (fun _ _ => false)

theorem sameScript (ops : Operations) (k : Kit) (w : Deployment.Workspace)
    (p : Plan) (b : ops.base.Body) (s : Script) (allowed : Services → Prop) :
    Matches (changeApplication ops) k w p b s allowed ↔ Matches ops k w p b s allowed :=
  sameScriptFor ops (fun _ _ => false) k w p b s allowed

theorem samePreparation (ops : Operations) (k : Kit) (w : Deployment.Workspace) :
    RustOps.prepare (Rust.language (project (changeApplication ops))) k w =
    RustOps.prepare (Rust.language (project ops)) k w :=
  samePreparationFor ops (fun _ _ => false) k w

theorem preservesPilot (ops : Operations) (h : CargoPilot.Rule (project ops)) :
    CargoPilot.Rule (project (changeApplication ops)) :=
  preservesPilotFor ops (fun _ _ => false) h

theorem stillInsufficient (host : Provisioning) (ops : Operations) (odin : Odin.Primitives)
    (w : Deployment.Workspace) (p : Plan)
    (ws : Deployment.workspace (encode Revision.sources) (Deployment.arguments .offline) = some w)
    (chosen : inputs (kit host.baseline) (ops.abi (kit host.baseline)) w = some p) :
    ¬ ∃ o, Duties ⟨host,project (changeApplication ops),odin⟩ o := by
  intro proofs
  obtain ⟨_,_,_,absurd⟩ := requiredSelection host ops odin (fun _ _ => false)
    .offline w p ws chosen proofs
  cases absurd

end Production.Standard.Final.Binding.PackageOps.ScriptRule
