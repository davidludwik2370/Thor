import P3ProcessVet

/- Only a handoff can create a spawn. Only a renderer record after a
   started analysis can create a memory verdict. A failed projection
   terminates the observation, never the user's process with a diagnostic.
   Compiler events concern the pinned executable, not the language oracle. -/
namespace Production.Standard.Provision.Process
open PartC Native
set_option autoImplicit false

-- Observations which are independent of the wait and analysis protocols.
inductive Action where
  | sourceWrite (change : SourceWrite)
  | select (tree : Tree) (settings : List String) (locations : List (Site × Site))
  | invoke (tool : ThorShipCall.Call)
  | host (effect : Effect)
  | report (diagnostic : Notice)
  | linked (image : Binary)
  | published (image : Binary)
  | issued
  | abandon
  | internal (message : String)

def Action.event : Action → Native.Event
  | .sourceWrite x => .sourceWrite x
  | .select tree settings locations => .select tree settings locations
  | .invoke c => .invoke c
  | .host e => .host e
  | .report n => .report n
  | .linked b => .linked b
  | .published b => .published b
  | .issued => .issued
  | .abandon => .abandon
  | .internal msg => .internal msg

-- One transition of the externally interpreted Rust binary. The native
-- continuation after a successful spawn belongs to that same transition.
inductive Pulse (S W : Type) where
  | memo (op : Lookup) (reply : Option ThorInput.Bytes) (resume : Option ThorInput.Bytes → S)
  | advance (action : Option Action) (next : S)
  | analysis (mark : Mark) (next : S)
  | transfer (child : Spawn) (waiting : W)
  | exit (status : Int) (out : Option Returned)
  | fault (why : String)

structure Kernel where
  engine : Engine
  parent : Parent
  State : Type
  rust : Kit → Revision.SourceTree → List String → Option Artifact
  start : Invocation → State
  step : State → Pulse State parent.State

inductive Cursor (k : Kernel) where
  | running (core : k.State) (analysis : Option Session)
  | waiting (child : Spawn) (continuation : k.parent.State)

def invalid := "unmatched native analysis event"

def project {k : Kernel} (s : Option Session) :
    Pulse k.State k.parent.State → Instruction (Cursor k)
  | .memo op v f => .memo op v (fun w => .running (f w) s)
  | .advance a next => .next (a.map Action.event) (.running next s)
  | .analysis m next =>
    match account s m with
    | some (a,r) => .next (r.map Native.Event.verdict) (.running next a)
    | none => .fault invalid
  | .transfer child post =>
    if s.isSome then .fault invalid else .next (some (.spawn child)) (.waiting child post)
  | .exit n out => if s.isSome then .fault invalid else .exit n out
  | .fault why => .fault why

def Kernel.instruction (k : Kernel) : Cursor k → Instruction (Cursor k)
  | .running q s => project s (k.step q)
  | .waiting .. => .exit 0 none

-- The translation prefix ends at the handoff. Child execution and
-- the parent's real shell status are obligations after this boundary.
def Kernel.continueAt (k : Kernel) : Cursor k → Spawn → Observation → Option Int → Prop
  | .running .., _, _, _ => False
  | .waiting child q, requested, o, status =>
    requested = child ∧ k.parent.Outcome q (notify o) status

def Kernel.host (k : Kernel) : Host where
  State := Cursor k
  rust := k.rust
  start j := .running (k.start j) none
  step := k.instruction
  execute := k.engine.runs
  resume := k.continueAt

-- Fix the actual OS and byte interpreter first. Generic Host remains
-- available for the erasure lemma and for deliberately faulty examples.
structure SiteModel where
  depot : Deployment
  kernel : Kernel
  read : Reader

def SiteModel.system (m : SiteModel) : System := ⟨m.depot,m.kernel.host,m.read⟩
abbrev SiteModel.tools (m : SiteModel) := m.system.tools
abbrev SiteModel.direct (m : SiteModel) := m.system.direct

variable {k : Kernel} {st : Cursor k} {child : Spawn} {o : Observation} {status : Option Int}

theorem bound (resumed : k.continueAt st child o status) :
    ∃ q, st = .waiting child q ∧ k.parent.Outcome q (notify o) status := by
  cases st with
  | running => contradiction
  | waiting c q => exact ⟨q,by rw [show child = c from resumed.1],resumed.2⟩

theorem sameChild {other out code} (r : k.continueAt st child o status)
    (s : k.continueAt st other out code) : child = other := by
  obtain ⟨q,rfl,_⟩ := bound r
  exact s.1.symm

theorem sameResult {out code} (r : k.continueAt st child o status)
    (s : k.continueAt st child out code) (same : notify o = notify out) : status = code := by
  obtain ⟨q,rfl,done⟩ := bound r
  exact Parent.exactStatus (same ▸ done : k.parent.Outcome q (notify out) status) s.2

end Production.Standard.Provision.Process
