import P3FinalSource

/- One Odin tool transaction. Parsing the delivered image and launching
   a compiler process use the same program, cwd, flags, package roots and
   adaptive dependency reads. Only the physical launch has an attempt
   number and resource limits. -/
namespace Production.Standard.Final.External
open PartC (Platform Tree)
open Provision Provision.Process
open ThorInput (Bytes)
open ThorShipCall (Call)
set_option autoImplicit false

-- Equipment is an inventory of installed tools and available services,
-- queried before any project is selected. A collection name *and* its
-- physical path have to be available. Baseline commands share support.
structure Equipment where
  executable : Kit → String → Bytes → Prop
  root : Kit → String → String × String → Prop
  profile : Kit → Scope.Profile → Prop

def registry (e : Equipment) : Provision.Catalog where
  available := e.executable
  collections k tool flags := ∃ rs, flags.mapM Argv.collection = some rs ∧
    ∀ r ∈ rs, e.root k tool r
  extra := e.profile

structure Site where
  equipment : Equipment
  baseline : Platform
  width : ["amd64","arm64","aarch64"].contains baseline.host.2
  installed : Ready (registry equipment) baseline (defaultTool baseline)
  provisioned : Provisioned
  served : supplied provisioned baseline (defaultTool baseline)

def depot (s : Site) : Deployment := ⟨registry s.equipment,s.baseline,s.width,s.installed⟩

structure Limits where
  number : Nat
  resource : Nat
  external : Bytes

def limits (p : Platform) (index : Nat) : Limits :=
  ⟨index,p.budget index,p.external index⟩

-- The interpreter returns no program only for a completed native
-- rejection. A missing read, an unsupported request or an interrupted
-- service is never such an answer. A native check can succeed yet a
-- later invocation fail to spawn or link.
inductive NativeCheck where
  | rejected
  | accepted (code : Production.Program)

def NativeCheck.program : NativeCheck → Option Production.Program
  | .rejected => none
  | .accepted code => some code

structure Transaction where
  check : NativeCheck
  finish : Limits → Option Driver.Return

def Transaction.reply (t : Transaction) (resources : Limits) : Option Driver.Return := do
  let r ← t.finish resources
  match t.check with
  | .accepted _ => return r
  | .rejected =>
    guard (r.status != .exit 0 && r.output.isNone)
    return r

-- This is the inherited semantics of Odin, including its own linker.
-- It receives no Thor source judgment, generated origin map or intended
-- target interface. Extra files are read with Task.ask on the snapshot.
abbrev OdinTool := Kit → Bytes → Operations → String → Call → Tree → ThorShipReads.Task Transaction

structure Tools where
  native : Inherited
  odin : OdinTool
  cargo : Kit → Revision.SourceTree → List String → Option Artifact

def transaction (tools : Tools) (exe : Bytes) (p : Platform) (cwd : String)
    (c : Call) (roots : Tree) :=
  if binary p c.1 = some exe then
    tools.odin (kit p) exe (tools.native (kit p) exe) cwd c roots
  else .fail

def read (tools : Tools) : Reader := fun exe p cwd c roots =>
  ThorShipReads.bind (transaction tools exe p cwd c roots) fun t => .done t.check.program

-- Driver passes the entire snapshot. Start.reader and Launch.read
-- have already selected its immediate roots on the semantic side.
def invoke (tools : Tools) : Driver.Service := fun exe p index cwd c disk => do
  let root ← Launch.entry c
  let job := ThorShipReads.bind (Production.Start.select root) (transaction tools exe p cwd c)
  let t ← ThorShipReads.run (Production.Surface.contents disk) job
  t.reply (limits p index)

-- The processor supplies the revision. Never replace it with a
-- successful local artifact, or compile a different profile on retry.
def rust (tools : Tools) (host : Kit) (files : Revision.SourceTree) (args : List String) :=
  if args = Native.buildArgs then tools.cargo host files args else none

end Production.Standard.Final.External
