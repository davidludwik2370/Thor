import RustPrefix
import CargoOperations

namespace Production.Standard.Final.Binding.PackageOps.Segment
open Boundary Boundary.Contracts Provision Independent.RustSegment
open Independent.Cargo.Inputs (Plan Env)
set_option autoImplicit false

-- A finite sequence of forced legal transitions. Exhibiting one good
-- path alone cannot discard an alternative fault, exit or infinite path.
inductive Advance (m : RustOps.Machine) : m.State → m.State → Prop where
  | done (s) : Advance m s s
  | step {a b z} {e : Option Event} (legal : RustOps.legal (.next e b))
      (only : ∀ op, m.step a op ↔ op = .next e b)
      (tail : Advance m b z) : Advance m a z

theorem builds (m : RustOps.Machine) (f : m.State → Option Deployment.Expansion)
    (u : Deployment.Expansion) {a z : m.State} (path : Advance m a z) :
    m.Builds f a u ↔ m.Builds f z u := by
  induction path with
  | done => exact Iff.rfl
  | @step a b z e legal only _ ih =>
    refine Iff.trans ?_ ih
    have begins := (only _).mpr rfl
    constructor
    · intro h
      have before (q) (seen : m.Reach b q) : m.Reach a q := by
        induction seen with
        | initial => exact .advance .initial begins
        | advance _ step pre => exact .advance pre step
      exact ⟨fun q seen => h.1 q (before q seen),h.2.1.inv ⟨e,begins⟩,
        fun q seen => h.2.2 q (before q seen)⟩
    · intro h
      have splitPath (q) (seen : m.Reach a q) : q = a ∨ m.Reach b q := by
        induction seen with
        | initial => exact .inl rfl
        | @advance q r event _ step pre =>
          rcases pre with rfl | rest
          · cases (only _).mp step
            exact .inr .initial
          · exact .inr (.advance rest step)
      refine ⟨?_,.intro _ ?_,?_⟩
      · intro q seen
        rcases splitPath q seen with rfl | tail
        · refine ⟨⟨_,begins⟩,?_⟩
          intro op step
          rw [(only _).mp step]
          exact legal
        · exact h.1 q tail
      · rintro r ⟨_,step⟩
        cases (only _).mp step
        exact h.2.1
      · intro q seen op next
        rcases splitPath q seen with rfl | tail
        · rw [(only _).mp next]
          trivial
        · exact h.2.2 q tail op next

-- An obligation on the surrounding Rust semantics, not a rule granting
-- successful parsing, resolution, startup, writes or termination. The
-- caller must justify the live entry offset and standard library bindings.
structure Front (ops : Operations) (k : Kit) (w : Deployment.Workspace) (p : Plan)
    (body : ops.base.Body) (offset : Nat) (code : Code) (other : Env)
    (next : Residual) (resume : Residual → ops.base.Registers) : Prop where
  validOffset : offset ≤ w.script.length
  matched : run code (environment p.cfg other) {} (w.script.drop offset) = some next
  path : Advance (Rust.machine (project ops) ⟨k,.script w,body⟩)
    (ops.base.script body w) (resume next)
  visible : ops.base.snapshot (resume next) = ⟨w.files,next.state.output⟩

theorem prepareSuffix (ops : Operations) (k : Kit) (w : Deployment.Workspace) (p : Plan)
    (chosen : inputs k (ops.abi k) w = some p) (u : Deployment.Expansion)
    (body : ops.base.Body) (typed : ops.elaborateScript k w p = some body)
    {offset : Nat} {code : Code} {other : Env} {next : Residual}
    {resume : Residual → ops.base.Registers}
    (front : Front ops k w p body offset code other next resume) :
    RustOps.prepare (Rust.language (project ops)) k w = some u ↔
    (Rust.machine (project ops) ⟨k,.script w,body⟩).Builds
      (fun q => expansion ops k w p (ops.base.snapshot q)) (resume next) u := by
  rw [preparation ops k w p chosen u]
  unfold computes
  rw [typed]
  have same := builds _ (fun q => expansion ops k w p (ops.base.snapshot q)) u front.path
  constructor
  · rintro ⟨otherBody,h,ok⟩
    cases Option.some.inj h
    exact same.mp ok
  · intro ok
    exact ⟨body,rfl,same.mpr ok⟩

end Production.Standard.Final.Binding.PackageOps.Segment
