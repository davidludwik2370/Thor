import CargoDirectives
import HostRust

/- A structured input to independent Rust semantics. The application, the
   script, the SDK and library artifacts still have to be interpreted.
   No premises about a successful build or an expected Thor answer. -/
namespace Production.Standard.Final.Binding.PackageOps
open Boundary Boundary.Contracts Provision
open Independent.Cargo Independent.Cargo.Inputs
set_option autoImplicit false

def facts (k : Kit) (abi : String) : Facts :=
  let os := if k.host.1 == "darwin" then "macos" else k.host.1
  ⟨os,abi,if os == "windows" then .windows else .unix⟩

def option (args : List String) (key : String) : Option String :=
  ((args.dropWhile (· != key)).drop 1).head?

-- The deployment workspace has already checked the recipe, file identity
-- and unique paths. Preserve the full workspace for script and module I/O.
def inputs (k : Kit) (abi : String) (w : Deployment.Workspace) : Option Plan := do
  let args := w.invocation
  guard (Deployment.supported k.host)
  guard ([Deployment.Recipe.offline,.source,.bundle,.development].any fun r =>
    args == Deployment.arguments r)
  let path ← option args "--manifest-path"
  let dir := (path.splitOn "/").dropLast
  let jobs := (option args "-j").bind String.toNat?
  let p ← plan (facts k abi) k.environment dir (option args "--bin")
    (args.contains "--offline") jobs w.manifest w.lock w.config
  guard (present p dir w.files)
  return p

-- The same plan drives script checking and expansion. Support describes
-- dependency products, not the output binary. The real script still has
-- to typecheck, terminate normally and produce these observable bytes.
structure Operations where
  base : Rust.Primitives
  abi : Kit → String
  elaborateScript : Kit → Deployment.Workspace → Plan → Option base.Body
  support : Kit → Deployment.Workspace → Plan → Snapshot → Option Support

def expansion (ops : Operations) (k : Kit) (w : Deployment.Workspace)
    (p : Plan) (s : Snapshot) : Option Deployment.Expansion := do
  let d ← directives p.packageInfo.binary s.stdout
  let aux ← ops.support k w p s
  return ⟨p.binary,aux.generated,compileFlags p d aux,compileEnv d aux⟩

-- An unsupported package keeps its existing semantic obligations. A
-- failed step of a recognized package may never retry through the base.
def project (ops : Operations) : Rust.Primitives := {ops.base with
  typecheck := fun k src =>
    match src with
    | .script w =>
      match inputs k (ops.abi k) w with
      | some p => ops.elaborateScript k w p
      | none => ops.base.typecheck k src
    | .binary _ => ops.base.typecheck k src
  cargo := fun k w s =>
    match inputs k (ops.abi k) w with
    | some p => expansion ops k w p s
    | none => ops.base.cargo k w s}

theorem selectedScript (ops : Operations) (k : Kit) (w : Deployment.Workspace)
    (p : Plan) (h : inputs k (ops.abi k) w = some p) :
    (project ops).typecheck k (.script w) = ops.elaborateScript k w p ∧
    (project ops).cargo k w = expansion ops k w p := by
  constructor
  · simp [project,h]
  · funext s; simp [project,h]

-- Builds prohibits silent divergence and all abnormal exits. Extract an
-- actual terminal state instead of assuming that the product was emitted.
theorem terminal (m : RustOps.Machine) (start : m.State) (f : m.State → Option Deployment.Expansion)
    (u : Deployment.Expansion) (ok : m.Builds f start u) :
    ∃ q, m.Reach start q ∧ m.step q (.exit 0) ∧ f q = some u := by
  have visit (q : m.State) (acc : Acc (fun r q => ∃ e, m.step q (.next e r)) q)
      (seen : m.Reach start q) :
      ∃ r, m.Reach start r ∧ m.step r (.exit 0) ∧ f r = some u := by
    induction acc with
    | intro q _ ih =>
      obtain ⟨op,h⟩ := (ok.1 q seen).1
      have endOk := ok.2.2 q seen op h
      cases op with
      | next e r => exact ih r ⟨e,h⟩ (.advance seen h)
      | exit status =>
        split at endOk
        · contradiction
        · rename_i eq
          rw [eq] at h
          exact ⟨q,seen,h,endOk⟩
        · contradiction
      | fault | undefined => contradiction
  exact visit start ok.2.1 .initial

-- A product is determined by the machine, never by the caller's choice.
theorem unique (m : RustOps.Machine) (start : m.State) (f : m.State → Option Deployment.Expansion)
    (u v : Deployment.Expansion) (one : m.Builds f start u) (two : m.Builds f start v) :
    v = u := by
  obtain ⟨q,seen,stop,first⟩ := terminal m _ f u one
  have second : f q = some v := two.2.2 q seen _ stop
  exact Option.some.inj (second.symm.trans first)

def computes (ops : Operations) (k : Kit) (w : Deployment.Workspace) (p : Plan)
    (u : Deployment.Expansion) : Prop :=
  ∃ b : ops.base.Body, ops.elaborateScript k w p = some b ∧
    let obj : Rust.Typed (project ops) := ⟨k,.script w,b⟩
    let m := Rust.machine (project ops) obj
    m.Builds (fun q => expansion ops k w p (ops.base.snapshot q)) (ops.base.script b w) u

theorem preparation (ops : Operations) (k : Kit) (w : Deployment.Workspace) (p : Plan)
    (chosen : inputs k (ops.abi k) w = some p) (u : Deployment.Expansion) :
    RustOps.prepare (Rust.language (project ops)) k w = some u ↔ computes ops k w p u := by
  classical
  obtain ⟨typed,post⟩ := selectedScript ops k w p chosen
  have elaborated : (Rust.language (project ops)).elaborate k (.script w) =
      (ops.elaborateScript k w p).map (fun b => (⟨k,.script w,b⟩ : Rust.Typed (project ops))) := by
    change Rust.elaborate (project ops) k (.script w) = _
    unfold Rust.elaborate
    rw [typed]
    cases ops.elaborateScript k w p <;> rfl
  unfold RustOps.prepare computes
  rw [elaborated]
  cases hb : ops.elaborateScript k w p with
  | none =>
    constructor
    · intro bad; contradiction
    · rintro ⟨_,bad,_⟩; contradiction
  | some b =>
    let obj : Rust.Typed (project ops) := ⟨k,.script w,b⟩
    let m := Rust.machine (project ops) obj
    let f := Rust.product (project ops) obj
    let result := m.Builds f (ops.base.script b w)
    have agree : f = (fun q => expansion ops k w p (ops.base.snapshot q)) := by
      funext q
      change (project ops).cargo k w (ops.base.snapshot q) = _
      rw [post]
    change (if h : ∃ t, result t ∧ ∀ v, result v → v = t then some (Classical.choose h) else none)
      = some u ↔ _
    constructor
    · intro built
      split at built
      · rename_i h
        have yes := (Classical.choose_spec h).1
        rw [Option.some.inj built] at yes
        refine ⟨b,rfl,?_⟩
        change m.Builds f _ _ at yes
        rw [agree] at yes
        exact yes
      · contradiction
    · rintro ⟨other,eq,yes⟩
      cases Option.some.inj eq
      have ok : result u := by
        change m.Builds f _ _
        rw [agree]
        exact yes
      have one : ∃ t, result t ∧ ∀ v, result v → v = t :=
        ⟨u,ok,fun v hv => unique m _ f u v ok hv⟩
      rw [dite_eq_left one]
      exact congrArg some (unique m _ f u _ ok (Classical.choose_spec one).1)

def completed (ops : Operations) (k : Kit) (w : Deployment.Workspace) (p : Plan)
    (u : Deployment.Expansion) : Prop :=
  ∃ b : ops.base.Body, ops.elaborateScript k w p = some b ∧
    let obj : Rust.Typed (project ops) := ⟨k,.script w,b⟩
    let m := Rust.machine (project ops) obj
    ∃ q, m.Reach (ops.base.script b w) q ∧ m.step q (.exit 0) ∧
      let s := ops.base.snapshot q
      ∃ d aux, directives p.packageInfo.binary s.stdout = some d ∧
        ops.support k w p s = some aux ∧
        u = ⟨p.binary,aux.generated,compileFlags p d aux,compileEnv d aux⟩

theorem prepared (ops : Operations) (k : Kit) (w : Deployment.Workspace) (p : Plan)
    (chosen : inputs k (ops.abi k) w = some p) (u : Deployment.Expansion)
    (built : RustOps.prepare (Rust.language (project ops)) k w = some u) :
    completed ops k w p u := by
  obtain ⟨b,hb,yes⟩ := (preparation ops k w p chosen u).mp built
  let obj : Rust.Typed (project ops) := ⟨k,.script w,b⟩
  let m := Rust.machine (project ops) obj
  obtain ⟨q,seen,stop,hit⟩ := terminal m _ _ u yes
  refine ⟨b,hb,q,seen,stop,?_⟩
  simp only [expansion,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at hit
  obtain ⟨d,direct,aux,support,eq⟩ := hit
  exact ⟨d,aux,direct,support,eq.symm⟩

-- This only characterizes the recognized input. The proof of successful
-- execution of the reviewed script stays with the compiler obligation.
theorem application (ops : Operations) (k : Kit) (fs : Files) (args : List String)
    (w : Deployment.Workspace) (p : Plan)
    (openFiles : Deployment.workspace fs args = some w)
    (chosen : inputs k (ops.abi k) w = some p) (c : Crate)
    (resolved : RustOps.resolve (Rust.language (project ops)) k fs args = some c) :
    c.root = p.binary ∧
    ∃ u, computes ops k w p u ∧ c.files = fs ++ u.additional ∧
      c.flags = u.flags ∧ c.environment = u.environment ∧
      (ops.base.typecheck k (.binary c)).isSome := by
  simp only [RustOps.resolve,Deployment.resolve,openFiles,RustOps.accepted,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at resolved
  obtain ⟨c',⟨_,_,w',eq,u,built,_,_,_,_,cEq⟩,obj,typed,cc⟩ := resolved
  cases eq
  cases cc
  cases cEq
  have done := prepared ops k w p chosen u built
  obtain ⟨_,_,_,_,_,_,_,_,_,out⟩ := done
  refine ⟨by rw [out],u,(preparation ops k w p chosen u).mp built,rfl,rfl,rfl,?_⟩
  change Rust.elaborate (project ops) k (.binary _) = some obj at typed
  unfold Rust.elaborate at typed
  cases eq : (project ops).typecheck k (.binary ⟨u.entry,fs ++ u.additional,u.flags,u.environment⟩) with
  | none => rw [eq] at typed; contradiction
  | some b => exact Option.isSome_iff_exists.mpr ⟨b,eq⟩

end Production.Standard.Final.Binding.PackageOps
