import CargoOperations
import RustBuildSyntax

/- Provisional boundary for the supported grammar. Outcomes constrain
   only terminal observations. Typing, progress, all-path termination
   and the actual expansion stay outside the external rule. -/
namespace Production.Standard.Final.Binding.PackageOps.ScriptRule
open Boundary Boundary.Contracts Provision
open Independent.Cargo.Inputs (Plan Env)
open Independent.BuildScript (Script recognized run)
open Independent.BuildOps (Report Host)
set_option autoImplicit false

def success {σ : Type} : RustOps.Step σ → Option Bool
  | .next .. => none
  | .exit n => some (n == 0)
  | .fault _ | .undefined => some false

def observed (m : RustOps.Machine) (start : m.State) (v : Snapshot) (ok : Bool) : Prop :=
  ∃ q op, m.Reach start q ∧ m.step q op ∧ success op = some ok ∧ m.visible q = v

def total (m : RustOps.Machine) (start : m.State) : Prop :=
  m.Defined start ∧ Acc (fun r q => ∃ e, m.step q (.next e r)) start

-- Quantify over *all* reachable stops, including exceptional ones.
-- Neither an empty set nor a single successful path proves preparation.
theorem stops (m : RustOps.Machine) (start : m.State) (f : Snapshot → Option Deployment.Expansion)
    (u : Deployment.Expansion) :
    m.Builds (fun q => f (m.visible q)) start u ↔
      total m start ∧ (∃ v, observed m start v true) ∧
      ∀ v ok, observed m start v ok → ok = true ∧ f v = some u := by
  constructor
  · intro h
    obtain ⟨q,seen,step,_⟩ := terminal m _ _ _ h
    refine ⟨⟨h.1,h.2.1⟩,⟨_,q,.exit 0,seen,step,rfl,rfl⟩,?_⟩
    rintro v ok ⟨r,op,reach,ran,status,rfl⟩
    have good := h.2.2 r reach op ran
    split at good
    · contradiction
    · exact ⟨(Option.some.inj status).symm,good⟩
    · contradiction
  · rintro ⟨⟨defined,acc⟩,_,all⟩
    refine ⟨defined,acc,?_⟩
    intro q seen op step
    cases op with
    | next => trivial
    | exit status =>
      obtain ⟨ok,hit⟩ := all _ (status == 0) ⟨q,_,seen,step,rfl,rfl⟩
      rw [eq_of_beq ok]
      exact hit
    | fault _ | undefined =>
      have bad := (all _ false ⟨q,_,seen,step,rfl,rfl⟩).1
      contradiction

structure Services where
  extra : Env
  calls : Independent.BuildOps.Host

def execute (w : Deployment.Workspace) (p : Plan) (s : Script) (service : Services) :=
  run s w.script w.files (p.script.splitOn "/").dropLast (p.cfg.family == .windows)
    (Independent.RustSegment.environment p.cfg service.extra) service.calls

def machine (ops : Operations) (k : Kit) (w : Deployment.Workspace) (b : ops.base.Body) :=
  Rust.machine (project ops) ⟨k,.script w,b⟩

-- The allowed services must be supplied independently by the installation
-- and OS rules. Every permitted alternative needs an interpretation.
-- Equate observations in both directions, without referring to a desired
-- product, the compiler revision or any production obligation.
structure Matches (ops : Operations) (k : Kit) (w : Deployment.Workspace) (p : Plan)
    (b : ops.base.Body) (s : Script) (allowed : Services → Prop) : Prop where
  source : recognized s w.script
  covers : ∀ service, allowed service → (execute w p s service).isSome
  agree : ∀ v ok, observed (machine ops k w b) (ops.base.script b w) v ok ↔
    ∃ service r, allowed service ∧ execute w p s service = some r ∧
      v = ⟨w.files,r.stdout⟩ ∧ ok = r.error.isNone

def allResults (ops : Operations) (k : Kit) (w : Deployment.Workspace) (p : Plan)
    (s : Script) (allowed : Services → Prop) (u : Deployment.Expansion) : Prop :=
  (∃ service, allowed service) ∧
  ∀ service, allowed service → ∃ r, execute w p s service = some r ∧ r.error = none ∧
    expansion ops k w p ⟨w.files,r.stdout⟩ = some u

theorem preparationIff (ops : Operations) (k : Kit) (w : Deployment.Workspace) (p : Plan)
    (chosen : inputs k (ops.abi k) w = some p)
    (b : ops.base.Body) (typed : ops.elaborateScript k w p = some b)
    (s : Script) (allowed : Services → Prop) (law : Matches ops k w p b s allowed)
    (u : Deployment.Expansion) :
    RustOps.prepare (Rust.language (project ops)) k w = some u ↔
      total (machine ops k w b) (ops.base.script b w) ∧ allResults ops k w p s allowed u := by
  rw [preparation ops k w p chosen u]
  unfold computes
  rw [typed]
  have exactStops := stops (machine ops k w b) (ops.base.script b w) (expansion ops k w p) u
  constructor
  · rintro ⟨obj,eq,yes⟩
    cases Option.some.inj eq
    obtain ⟨t,⟨v,first⟩,every⟩ := exactStops.mp yes
    obtain ⟨e,_,perm,_⟩ := (law.agree _ _).mp first
    refine ⟨t,⟨e,perm⟩,?_⟩
    intro service ok
    obtain ⟨r,ran⟩ := Option.isSome_iff_exists.mp (law.covers service ok)
    have hit := every _ _ ((law.agree _ _).mpr ⟨service,r,ok,ran,rfl,rfl⟩)
    exact ⟨r,ran,Option.isNone_iff_eq_none.mp hit.1,hit.2⟩
  · rintro ⟨t,⟨e,perm⟩,all⟩
    obtain ⟨r,ran,noError,_⟩ := all e perm
    refine ⟨b,rfl,exactStops.mpr ⟨t,⟨_,(law.agree _ _).mpr ⟨e,r,perm,ran,rfl,?_⟩⟩,?_⟩⟩
    · rw [noError]; rfl
    · intro v ok hit
      obtain ⟨e',other,yes,exec,rfl,rfl⟩ := (law.agree _ _).mp hit
      obtain ⟨r',run',good,out⟩ := all e' yes
      cases Option.some.inj (exec.symm.trans run')
      exact ⟨by rw [good]; rfl,out⟩

theorem failureExcludes (ops : Operations) (k : Kit) (w : Deployment.Workspace) (p : Plan)
    (chosen : inputs k (ops.abi k) w = some p)
    (b : ops.base.Body) (typed : ops.elaborateScript k w p = some b)
    (s : Script) (allowed : Services → Prop) (law : Matches ops k w p b s allowed)
    (svc : Services) (ok : allowed svc) (r : Report) (ran : execute w p s svc = some r)
    (failed : r.error ≠ none) :
    RustOps.prepare (Rust.language (project ops)) k w = none := by
  cases h : RustOps.prepare (Rust.language (project ops)) k w with
  | none => rfl
  | some u =>
    obtain ⟨other,hit,clean,_⟩ :=
      ((preparationIff ops k w p chosen b typed s allowed law u).mp h).2.2 svc ok
    cases Option.some.inj (hit.symm.trans ran)
    contradiction

end Production.Standard.Final.Binding.PackageOps.ScriptRule
