import P3ProcessHost
import P3ChildRoute

/- The ordinary compiler observation and the isolated sender consult
   one Odin process interface. The Rust interpreter can request a command,
   but cannot emit a launch or a linked executable as an unchecked event. -/
namespace Production.Standard.Provision.Process
open PartC Native
open ThorInput (Bytes)
open ThorShipCall (Call)
open Delivery.Child (Capture Status)
set_option autoImplicit false

namespace Driver

structure Output where
  path : String
  file : Artifact

structure Return where
  status : Status
  stdout : List UInt8 := []
  stderr : List UInt8 := []
  timedOut : Bool := false
  oversized : Bool := false
  output : Option Output := none

def Return.capture (r : Return) : Capture :=
  ⟨r.status,r.stdout.map UInt8.toNat,r.stderr.map UInt8.toNat,r.timedOut,r.oversized⟩

-- A compiler product is the physical output of this particular build.
-- A file left behind by a failed invocation is not a product.
def Return.product (c : Call) (r : Return) : Option Binary := do
  guard (c.2.1.head? == some "build" && r.status == .exit 0 && !r.timedOut && !r.oversized)
  let out ← r.output
  guard (!out.path.isEmpty)
  return ⟨out.path,out.file.bytes⟩

abbrev Service := Bytes → Platform → Nat → String → Call → Tree → Option Return

structure Context where
  platform : Platform
  cwd : String
  index : Nat := 0
  selected : Option Tree := none

def Context.opening (j : Invocation) : Context := ⟨j.attempt.platform,j.cwd,0,none⟩

-- Failed spawn (none) still resumes the driver. Its index is consumed.
def result (launch : Service) (ctx : Context) (c : Call) (files : Tree) := do
  let actual ← binary ctx.platform c.1
  launch actual ctx.platform ctx.index ctx.cwd c files

def Context.after (ctx : Context) : Context := {ctx with index := ctx.index+1}

inductive Command (S W : Type) where
  | step (op : Pulse S W)
  | invoke (call : Call) (resume : Option Return → S)

-- Capture the precise snapshot before handing control to the compiler.
-- Neither a callback nor a cache lookup can mutate it during the call.
inductive Mode (S : Type) where
  | user (ctx : Context) (q : S)
  | done (ctx : Context) (files : Tree) (c : Call) (resume : Option Return → S)

def carry {S W} (ctx : Context) : Pulse S W → Pulse (Mode S) W
  | .memo op ans next => .memo op ans (fun r => .user ctx (next r))
  | .advance (some (.invoke _)) _ | .advance (some (.linked _)) _ =>
    .fault "native result outside a compiler call"
  | .advance (some (.select tree flags map)) next =>
    .advance (some (.select tree flags map)) (.user {ctx with selected := some tree} next)
  | .advance (some .abandon) next =>
    .advance (some .abandon) (.user {ctx with selected := none} next)
  | .advance event next => .advance event (.user ctx next)
  | .analysis mark next => .analysis mark (.user ctx next)
  | .transfer child waiting => .transfer child waiting
  | .exit n out => .exit n out
  | .fault why => .fault why

def drive {S W} (launch : Service) (code : S → Command S W) :
    Mode S → Pulse (Mode S) W
  | .user ctx q =>
    match code q with
    | .step op => carry ctx op
    | .invoke c resume =>
      match ctx.selected with
      | none => .fault "compiler invocation without selected files"
      | some files => .advance (some (.invoke c)) (.done ctx files c resume)
  | .done ctx files c resume =>
    let reply := result launch ctx c files
    .advance ((reply.bind (Return.product c)).map Action.linked)
      (.user ctx.after (resume reply))

-- This interface has no capture field. The diagnostic interpretation
-- and settings belong to Thor and still need production correspondence.
structure Front where
  inputs : Platform → Bundle → Delivery.Routing.Flags.Inputs
  project : Attempt → Nat → Bundle → Delivery.Child.Decl.Project
  parser : Delivery.Child.Decl.Missing
  sources : Attempt → Bundle → Delivery.Child.Report.Sources

def adapter (launch : Service) (f : Front) : Delivery.Child.Services :=
  ⟨f.inputs,fun exe p i cwd c files => (launch exe p i cwd c files).map Return.capture,
    f.project,f.parser,f.sources⟩

end Driver

structure Station where
  depot : Deployment
  read : Reader
  compiler : Driver.Service
  engine : Engine
  parent : Parent
  State : Type
  rust : Kit → Revision.SourceTree → List String → Option Artifact
  start : Invocation → State
  step : State → Driver.Command State parent.State

def Station.site (s : Station) : SiteModel :=
  ⟨s.depot,
    ⟨s.engine,s.parent,Driver.Mode s.State,s.rust,fun j => .user (.opening j) (s.start j),
      Driver.drive s.compiler s.step⟩,
    s.read⟩

abbrev Station.tools (s : Station) := s.site.tools
def Station.services (s : Station) (f : Driver.Front) := Driver.adapter s.compiler f

end Production.Standard.Provision.Process
