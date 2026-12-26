import RustStaticBoundary

/- A proposed artifact can suggest a typed program or a precise error.
   Its producer is untrusted. Replay the independent static rules on
   the supplied job. This checker issues no dynamic or link judgment. -/
namespace Production.Standard.Final.Binding.ArtifactCheck
open Boundary Boundary.Contracts Provision
set_option autoImplicit false

-- Include the original workspace as well as the actual generated input.
-- Use exact lists. No digest, normalization or search-path heuristic.
structure Inputs where
  invocation : List String
  workspace : PartC.Tree
  target : String × String
  tools : PartC.Tree
  sdk : PartC.Tree
  hostEnv : List (String × String)
  root : String
  sources : PartC.Tree
  options : List String
  buildEnv : List (String × String)
  dependencies : List (String × String × String × List String)
  deriving DecidableEq

def inputs (catalog : PackageOps.Static.Origins) (m : Deployment.Recipe)
    (fs : PartC.Tree) (k : Kit) (c : Crate) : Inputs :=
  ⟨Deployment.arguments m, fs, k.host, k.tools, k.sdk, k.environment,
   c.root, c.files, c.flags, c.environment,
   (catalog k c).map fun d => (d.name,d.artifact,d.root,d.cfg)⟩

inductive Claim where
  | body (program : Independent.RustStatic.Program)
  | error (reason : Independent.RustStatic.Error)
  deriving DecidableEq

def result : Claim → Independent.RustStatic.Result
  | .body p => .ok p
  | .error e => .error e

structure Evidence where
  key : Inputs
  claim : Claim

def verify (catalog : PackageOps.Static.Origins) (m : Deployment.Recipe)
    (fs : PartC.Tree) (k : Kit) (c : Crate) (ev : Evidence) : Bool :=
  if ev.key = inputs catalog m fs k c then
    match PackageOps.Static.derive catalog k c with
    | none => false
    | some (.ok p) => decide (ev.claim = .body p)
    | some (.error e) => decide (ev.claim = .error e)
  else false

theorem exactCheck (catalog : PackageOps.Static.Origins) (m fs k c) (ev : Evidence) :
    verify catalog m fs k c ev = true ↔
      ev.key = inputs catalog m fs k c ∧
      PackageOps.Static.derive catalog k c = some (result ev.claim) := by
  unfold verify
  cases d : PackageOps.Static.derive catalog k c with
  | none => simp
  | some r => cases r <;> cases ev with | mk key claim => cases claim <;> simp [result] <;> exact fun _ => eq_comm

-- An untrusted artifact cannot enlarge the domain of the independent
-- rules. A missing decision and a recognized error stay distinct.
theorem scope (catalog : PackageOps.Static.Origins) (m fs k c) :
    (∃ ev, verify catalog m fs k c ev = true) ↔
    (PackageOps.Static.derive catalog k c).isSome = true := by
  constructor
  · rintro ⟨ev,h⟩
    rw [((exactCheck ..).mp h).2]; rfl
  · intro yes
    cases d : PackageOps.Static.derive catalog k c with
    | none => rw [d] at yes; cases yes
    | some r =>
      cases r with
      | ok p => exact ⟨⟨_,.body p⟩,(exactCheck ..).mpr ⟨rfl,d⟩⟩
      | error e => exact ⟨⟨_,.error e⟩,(exactCheck ..).mpr ⟨rfl,d⟩⟩

-- Replay connects to the *existing* resolver only under the proposed
-- independent typing rule and when Cargo actually supplied this crate.
theorem useEvidence (catalog : PackageOps.Static.Origins) (r : Rust.Primitives)
    (view : r.Body → Option Independent.RustStatic.Program) (law : PackageOps.Static.Rule catalog r view)
    (m fs k c ev)
    (prepared : Deployment.resolve (RustOps.prepare (Rust.language r)) k fs
      (Deployment.arguments m) = some c)
    (verified : verify catalog m fs k c ev = true) :
    match ev.claim with
    | .body p =>
      RustOps.resolve (Rust.language r) k fs (Deployment.arguments m) = some c ∧
      ∃ b, r.typecheck k (.binary c) = some b ∧ view b = some p
    | .error _ =>
      RustOps.resolve (Rust.language r) k fs (Deployment.arguments m) = none ∧
      r.typecheck k (.binary c) = none := by
  have replay := ((exactCheck ..).mp verified).2
  have selected := PackageOps.Static.decision catalog r view law k c _ replay
  have answer := law k c _ replay
  cases claim : ev.claim <;> rw [claim] at selected answer <;>
    exact ⟨by rw [RustOps.resolve,prepared]; exact selected, answer⟩

end Production.Standard.Final.Binding.ArtifactCheck
