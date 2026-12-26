import P3FinalPlatform

namespace Production.Standard.Final
open PartC (Platform Tree)
open Provision.Process
set_option autoImplicit false

-- Fixed independently of the Thor revision and of the claim to be
-- proved. None of these fields takes a Thor program or a proof of
-- successful compilation as its service or domain condition.
structure Installation where
  site : External.Site
  tools : External.Tools
  machine : External.Machine

namespace External

-- Remember the observed handoff, not a prediction about the final tree.
structure Cursor (S : Type) where
  platform : Platform
  cwd : String
  point : S
  selected : Option Tree := none

def start (h : Machine) (j : Native.Invocation) : Cursor h.State :=
  ⟨j.attempt.platform,j.cwd,h.load (.compiler j),none⟩

-- Replaying the selected files is justified only when the physical
-- reads, including negative answers, agree at the time of this launch.
-- Missing service on the actual disk still resumes the real driver with
-- no reply. An observation that changed cannot become a native rejection.
def checks {α : Type} (disk files : Tree) (job : ThorShipReads.Task α) : Bool :=
  let actual := Production.Surface.contents disk
  let selected := Production.Surface.contents files
  match ThorShipReads.capture actual job, ThorShipReads.capture selected job with
  | some (_,reads),some _ => ThorShipReads.valid selected reads
  | none,none => true
  | _,_ => false

def atLaunch (tools : Tools) (p : Platform) (cwd : String) (call : ThorShipCall.Call)
    (disk files : Tree) : Bool := Id.run do
  let some exe := Provision.binary p call.1 | return true
  let some root := Launch.entry call | return false
  let request := ThorShipReads.bind (Production.Start.select root) (transaction tools exe p cwd call)
  return sameRoots disk files call && checks disk files request

def step (tools : Tools) (h : Machine) (c : Cursor h.State) :
    Driver.Command (Cursor h.State) (Waiting h.State) :=
  let q := c.point
  let disk := h.files q
  let go := fun msg => {c with point := h.advance q msg}
  let next := go .next
  let event := fun a => Driver.Command.step (.advance (some a) next)
  let fault := fun why => Driver.Command.step (.fault why)
  match h.current q with
  | .internal => .step (.advance none next)
  | .cache op data => .step (.memo op data (fun reply => go (.cache reply)))
  | .prepare selection =>
    match snapshot selection disk with
    | none => fault "incomplete file selection"
    | some fs => .step (.advance (some (.select fs selection.flags selection.locations))
        {next with selected := some fs})
  | .discard => .step (.advance (some .abandon) {next with selected := none})
  | .invoke call =>
    if c.selected.any (atLaunch tools c.platform c.cwd call disk) then
      .invoke call (fun reply => go (.tool reply))
    else fault "compiler reads differ from selected snapshot"
  | .host effect => event (.host effect)
  | .notice n => event (.report n)
  | .vet mark => .step (.analysis mark next)
  | .write dir name =>
    match fileChange disk (h.files next.point) dir name with
    | none => fault "missing source write observation"
    | some change => event (.sourceWrite change)
  | .publish path =>
    match imageAt disk path with
    | some binary => event (.published binary)
    | none => fault "missing published image"
  | .issue => event .issued
  | .spawn args =>
    match handoff disk args with
    | some child => .step (.transfer child (.suspended q))
    | none => fault "missing child image"
  | .exit n => .step (.exit n (receipt (h.stdout q) disk))
  | .fault message => fault message

end External

def processStation (i : Installation) : Station where
  depot := External.depot i.site
  read := External.read i.tools
  compiler := External.invoke i.tools
  engine := External.engine i.machine
  parent := External.parent i.machine
  State := External.Cursor i.machine.State
  rust := External.rust i.tools
  start := External.start i.machine
  step := External.step i.tools i.machine

def reviewedStation (i : Installation) : Endpoint :=
  ⟨processStation i,i.site.provisioned,i.site.served⟩

-- Both independent definitions use the inherited operations belonging
-- to the same installation. This projection has no access to the Cargo
-- service, compiler, runtime observations, cache or selected outputs.
def sourceFor (i : Installation) := reviewedSource i.tools.native

end Production.Standard.Final
