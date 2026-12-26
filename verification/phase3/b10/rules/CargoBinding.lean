import CargoFragment
import HostRust

/- Provisional independent laws and a consistency witness. They are not
   assumptions of the production worksheet. -/
namespace Production.Standard.Final.Binding.CargoPilot
open Boundary Boundary.Contracts Provision
open Independent.Cargo
set_option autoImplicit false

def flags (t : Target) := ["--edition=" ++ t.edition]

def judgment (c : Crate) : Option Verdict := do
  guard (relative c.root && rustFile c.root && c.environment.isEmpty)
  guard (["2018","2021","2024"].any fun ed => c.flags == ["--edition=" ++ ed])
  classify (← read c.files c.root)

-- One explicit target, no alternative libraries, dependencies, overrides
-- or generated files. Each workspace is first read by Deployment.workspace.
def lock (bin : String) := ascii ("version = 4\n\n[[package]]\nname = \"" ++ bin ++
  "\"\nversion = \"0.1.0\"\n")

def simple (w : Deployment.Workspace) : Option Deployment.Expansion := do
  guard (classify w.script = some .returnsUnit)
  guard (w.config = [])
  let _ :: bin :: _ := quoted w.manifest | none
  guard (w.invocation == Deployment.arguments .offline || w.invocation == Deployment.arguments .source ||
    ((w.invocation == Deployment.arguments .bundle || w.invocation == Deployment.arguments .development) &&
      ((w.invocation.dropWhile (· != "--bin")).drop 1).head? == some bin))
  guard (w.lock == lock bin)
  guard (read w.files "rust/Cargo.toml" == some w.manifest)
  guard (read w.files "rust/Cargo.lock" == some w.lock)
  guard (read w.files ".cargo/config.toml" == some w.config)
  guard (read w.files "rust/build.rs" == some w.script)
  let t ← select w.files ["rust"] bin
  guard (rustFile t.root && t.root != "rust/build.rs")
  -- No enclosing workspace, legacy config or auto-selected library.
  -- Unrelated files, including documentation, need no bound.
  guard (!w.files.any (fun f => ["Cargo.toml",".cargo/config","rust/src/lib.rs"].contains f.1))
  let _ ← read w.files t.root
  return ⟨t.root,[],flags t,[]⟩

def statusTrace (s : Snapshot) (code : Int) : Trace
  | 0 => some ⟨s,.exit code,s⟩
  | _+1 => none

def exitTrace (s : Snapshot) := statusTrace s 0

private theorem visible (s : Snapshot) (code : Int) (t : Trace) : Visible (statusTrace s code) t ↔ t = statusTrace s code := by
  have events (n : Nat) :
      ((List.range (n+1)).filterMap (statusTrace s code)) = [⟨s,.exit code,s⟩] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ,List.filterMap_append,ih]; rfl
  have point (i : Nat) (f : Frame) :
      (∃ n, ((List.range n).filterMap (statusTrace s code))[i]? = some f) ↔ statusTrace s code i = some f := by
    constructor
    · rintro ⟨_|n,h⟩
      · simp at h
      · rw [events] at h
        cases i <;> simp [statusTrace] at h ⊢
        exact h
    · intro h
      exact ⟨1,by rw [events]; cases i <;> exact h⟩
  constructor
  · intro v
    funext i
    exact Option.ext fun f => (v i f).trans (point i f)
  · rintro rfl
    exact fun i f => (point i f).symm

-- A terminal transition rules out alternative outcomes only when it
-- is the sole possible first operation and the snapshots agree.
theorem onlyExit (m : RustOps.Machine) (q : m.State) (code : Int)
    (only : ∀ i, m.step q i ↔ RustOps.Step.exit code = i) (t : Trace) :
    (m.outcomes q).may t ↔ t = statusTrace (m.visible q) code := by
  let s := m.visible q
  constructor
  · rintro ⟨states,raw,⟨start,path⟩,view⟩
    have first := path 0
    rw [start] at first
    obtain ⟨i,step,emit⟩ := first
    rw [← (only _).mp step] at emit
    have done : ∀ n, states (n+1) = none := by
      intro n
      induction n with
      | zero => exact emit.2
      | succ n ih =>
        have next := path (n+1)
        rw [ih] at next
        exact next.2
    have eq : raw = statusTrace s code := by
      funext n
      cases n with
      | zero => exact emit.1
      | succ n =>
        have next := path (n+1)
        rw [done n] at next
        exact next.1
    rw [eq] at view
    exact (visible s code t).mp view
  · rintro rfl
    refine ⟨fun | 0 => some q | _+1 => none,statusTrace s code,⟨rfl,?_⟩,(visible s code _).mpr rfl⟩
    rintro (_|n)
    · exact ⟨.exit code,(only _).mpr rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl⟩

-- Require progress and exactly the observable return, without fixing
-- instruction counts, private representations or choosing a scheduler.
def normal (p : Rust.Primitives) (k : Kit) (c : Crate) : Prop :=
  ∀ disk a x, ∃ out initialFiles,
    RustOps.execution (Rust.language p) k c disk a x = some out ∧
    ∀ t, out.may t ↔ t = exitTrace ⟨initialFiles,[]⟩

structure Rule (p : Rust.Primitives) : Prop where
  script : ∀ k w u, simple w = some u →
    RustOps.prepare (Rust.language p) k w = some u
  unit : ∀ k c, judgment c = some .returnsUnit →
    RustOps.accepted (Rust.language p) k c = some c ∧ normal p k c
  invalid : ∀ k c, judgment c = some .invalid →
    RustOps.accepted (Rust.language p) k c = none

-- The same source text works at any allowed crate root. The actual
-- spelling survives in the accepted crate, including nested components.
theorem anyRoot {p : Rust.Primitives} (law : Rule p) (k : Kit) (c : Crate) (code : Bytes)
    (path : relative c.root) (ext : rustFile c.root) (env : c.environment = [])
    (edition : ["2018","2021","2024"].any fun ed => c.flags == ["--edition=" ++ ed])
    (found : read c.files c.root = some code) (body : classify code = some .returnsUnit) :
    RustOps.accepted (Rust.language p) k c = some c ∧ normal p k c := by
  apply law.unit
  simp only [judgment,path,ext,env,edition,found]
  exact body

-- A real call through both phases, including the deployment checks.
-- No entrypoint, source snapshot or target is supplied by a proof of Thor.
theorem resolve {p : Rust.Primitives} (law : Rule p) (k : Kit) (fs : Files) (args)
    (w : Deployment.Workspace) (u : Deployment.Expansion)
    (host : Deployment.supported k.host) (ws : Deployment.workspace fs args = some w)
    (selected : simple w = some u) (entry : (read fs u.entry).isSome)
    (unique : ((fs ++ u.additional).map Prod.fst).eraseDups.length == (fs ++ u.additional).length)
    (v : Verdict) (code : judgment ⟨u.entry,fs ++ u.additional,u.flags,u.environment⟩ = some v) :
    RustOps.resolve (Rust.language p) k fs args =
      match v with
      | .returnsUnit => some ⟨u.entry,fs ++ u.additional,u.flags,u.environment⟩
      | .invalid => none := by
  change (External.bytesAt fs u.entry).isSome = true at entry
  obtain ⟨bs,hit⟩ := Option.isSome_iff_exists.mp entry
  have distinct := eq_of_beq unique
  simp only [List.map_append,List.length_append] at distinct
  simp [RustOps.resolve,Deployment.resolve,host,ws,law.script k w u selected,hit,distinct,guard]
  cases v with
  | returnsUnit => exact (law.unit k _ code).1
  | invalid => exact law.invalid k _ code

end Production.Standard.Final.Binding.CargoPilot
