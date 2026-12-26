import ProofHandoff

namespace Production.Standard.Final.Binding.Cases
open Boundary Boundary.Contracts Boundary.Correspondence
set_option autoImplicit false

-- Same recipes and host, different language. A polymorphic positive
-- theorem about arbitrary records would include this impossible case.
def noRust (e : Imports) : Imports :=
  {e with rust := {e.rust with typecheck := fun _ _ => none}}

theorem rejectingRust (e : Imports) : ¬ ProductionStatement (documented (noRust e)) := by
  rintro ⟨_,all⟩
  obtain ⟨a,fs,args,u,x,t,_,_,ran⟩ := (all .source).1.rust
  change RustOps.execution (Rust.language (noRust e).rust) _ u fs a x = some t at ran
  simp [RustOps.execution,Rust.language,Rust.elaborate,noRust] at ran

def noOdin (e : Imports) : Imports :=
  {e with odin := {e.odin with elaborate := fun _ _ => .fail}}

theorem unavailableOdin (e : Imports) : ¬ ProductionStatement (documented (noOdin e)) := by
  rintro ⟨_,all⟩
  obtain ⟨exe,cwd,call,disk,roots,r,c,path,n,args,state,_,_,_,read,_⟩ := (all .bundle).1.odin
  simp only [reading,specifications,documented,OdinOps.read,Odin.language,Odin.check,noOdin,
    OdinOps.decideJob,ThorShipReads.bind] at read
  split at read <;> contradiction

example (e : Imports) : ¬ ∃ o, Duties (noRust e) o :=
  fun h => rejectingRust e ((exactSlots _).mp h)
example (e : Imports) : ¬ ∃ o, Duties (noOdin e) o :=
  fun h => unavailableOdin e ((exactSlots _).mp h)

-- A stronger control than an empty external domain. Refuse application
-- entry points below a directory while leaving build scripts intact.
-- The same physical provider still meets all six existing laws.
def flat (e : Imports) : Imports :=
  {e with rust := {e.rust with typecheck := fun kit unit =>
    match unit with
    | .script _ => e.rust.typecheck kit unit
    | .binary c => if c.root.contains '/' then none else e.rust.typecheck kit unit}}

private theorem resolveFlat (e : Imports) (r k fs args u) :
    (specifications (documented (flat e)) r).resolve k fs args = some u ↔
    (specifications (documented e) r).resolve k fs args = some u ∧
      u.root.contains '/' = false := by
  simp only [specifications,documented]
  split
  · unfold RustOps.resolve
    have same : RustOps.prepare (Rust.language (flat e).rust) =
        RustOps.prepare (Rust.language e.rust) := by
      funext kit w
      simp only [RustOps.prepare,Rust.language,Rust.elaborate,flat]
      cases e.rust.typecheck kit (.script w) <;> rfl
    rw [same]
    cases Deployment.resolve (RustOps.prepare (Rust.language e.rust)) k fs args with
    | none => simp
    | some c =>
      cases h : e.rust.typecheck k (.binary c) <;>
        cases nested : c.root.contains '/' <;>
        simp [RustOps.accepted,Rust.language,Rust.elaborate,flat,nested,h] <;> rintro rfl <;> simpa using nested
  · simp

private theorem executeFlat (e : Imports) (k u fs a x)
    (noDir : (u : Crate).root.contains '/' = false) :
    RustOps.execution (Rust.language (flat e).rust) k u fs a x =
    RustOps.execution (Rust.language e.rust) k u fs a x := by
  simp only [RustOps.execution,Rust.language,Rust.elaborate,flat,noDir,Bool.false_eq_true,ite_false]
  cases e.rust.typecheck k (.binary u) <;> rfl

theorem providerStillConforms (e : Imports) (r w)
    (h : Laws (specifications (documented e) r) w) :
    Laws (specifications (documented (flat e)) r) w := by
  refine ⟨h.installation,h.inherited,?_,h.loader,?_,h.odin⟩
  · intro k fs args u hit
    exact h.cargo k fs args u ((resolveFlat ..).mp hit).1
  · intro a fs args u im x b _kit hit ran built
    obtain ⟨prev,noDir⟩ := (resolveFlat ..).mp hit
    apply h.rust a fs args u im x b prev _ built
    change RustOps.execution (Rust.language (flat e).rust) _ u fs a x = some b at ran
    rw [executeFlat _ _ _ _ _ _ noDir] at ran
    exact ran

-- If the independent Rust witness is a top-level crate, the nonempty
-- domain checks can survive as well. This does not posit such a witness.
theorem keepsSample (e : Imports) (r : Deployment.Recipe)
    (live : Live (specifications (documented e) r))
    (a : PartC.Attempt) (fs args u x behavior)
    (top : (u : Crate).root.contains '/' = false)
    (base : a.platform = (specifications (documented e) r).site.baseline)
    (resolved : (specifications (documented e) r).resolve (Provision.kit a.platform) fs args = some u)
    (runs : (specifications (documented e) r).rust (Provision.kit a.platform) u fs a x = some behavior) :
    Live (specifications (documented (flat e)) r) := by
  obtain ⟨w,laws⟩ := live.consistent
  refine ⟨⟨w,providerStillConforms e r w laws⟩,
    ⟨a,fs,args,u,x,behavior,base,(resolveFlat ..).mpr ⟨resolved,top⟩,?_⟩,live.odin⟩
  change RustOps.execution (Rust.language (flat e).rust) _ u fs a x = some behavior
  rw [executeFlat _ _ _ _ _ _ top]
  exact runs

theorem flatCannotBuild (e : Imports) : ¬ ProductionStatement (documented (flat e)) := by
  rintro ⟨_,all⟩
  obtain ⟨live,rest⟩ := all .offline
  obtain ⟨w,laws⟩ := live.consistent
  obtain ⟨u,_,res,_⟩ := (rest w laws).1.built _ (.inl rfl)
  have hit := res.1
  have root := res.2.1
  change Deployment.issue .offline (specifications (documented (flat e)) .offline).resolve
    _ _ Native.buildArgs = some u at hit
  simp only [Deployment.issue] at hit
  split at hit
  · have h := ((resolveFlat ..).mp hit).2
    rw [root] at h
    simp at h
  · contradiction

end Production.Standard.Final.Binding.Cases
