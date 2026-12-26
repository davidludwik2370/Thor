import P3ExternalExecution

/- B9.3b. The documented meanings are fixed before varying the physical
   implementation. These laws apply to arbitrary packages. No argument is
   a Thor judgment, translation, proof, successful run or selected revision. -/
namespace Production.Standard.Final.Boundary.Contracts
open PartC (Platform Tree Attempt Input)
open Provision Provision.Process
open ThorInput (Bytes)
open ThorShipCall (Call)
set_option autoImplicit false

-- Cargo's resolved executable crate, including generated inputs and
-- dependency artifacts. A source unit contains no compiler image.
structure Crate where
  root : String
  files : Tree
  flags : List String
  environment : List (String × String)

-- A native check and the subsequent link are different judgments.
inductive Output where
  | checkOnly
  | otherFile (path : String)
  | executable (path : String)
  | linkError

inductive Decision where
  | rejected
  | accepted (code : Program) (output : Output)

-- Availability depends on the documented resource and OS choices.
-- A diagnostic contract can permit variations in the captured bytes.
inductive Service where
  | unavailable
  | interrupted
  | normal
  deriving DecidableEq

structure OdinRequest where
  decision : Decision
  service : External.Limits → Service
  reports : External.Limits → Delivery.Child.Capture → Prop

structure Specification where
  site : External.Site
  native : Inherited
  -- Some unit means that these inputs meet the documented executable
  -- build prerequisites, including dependencies, settings and scripts.
  resolve : Kit → Tree → List String → Option Crate
  -- Defined execution of that unit at these OS inputs, including any
  -- divergent behaviors. This receives no built image or loaded bytes.
  rust : Kit → Crate → Tree → Attempt → Input → Option (Outcomes Trace)
  -- Ordinary Odin on its own bytes, including adaptive dependency reads.
  odin : Kit → Bytes → Operations → String → Call → Tree → ThorShipReads.Task OdinRequest

def selected (s : Specification) (p : Platform) (word : String) (exe : Bytes) :=
  binary p word = some exe ∧ s.site.equipment.executable (kit p) word exe

def reading (s : Specification) (p : Platform) (exe : Bytes) (cwd : String)
    (call : Call) (roots disk : Tree) :=
  ThorShipReads.run (Surface.contents disk)
    (s.odin (kit p) exe (s.native (kit p) exe) cwd call roots)

-- No demands on private program identifiers or compiler data structures.
def Checks : Decision → External.NativeCheck → Prop
  | .rejected, .rejected => True
  | .accepted code _, .accepted actual =>
    Launch.Agrees code actual ∧
    (∀ i, code.accepts i → ∀ o, code.requiredChoices i o ↔ actual.requiredChoices i o) ∧
    ∀ es, code.hostEffects es ↔ actual.hostEffects es
  | _, _ => False

def Linked (host : Host) (p : Platform) (code : Program) (image : Native.Binary) :=
  ∀ args state, let ctx := PartC.Context.start args state
    let q := host.application p image ctx
    code.accepts ctx →
      (∀ es t, Steps host.motion q es t → ∃ tick, host.motion t tick) ∧
      Realizes ⟨code.behavior ctx,code.requiredChoices ctx⟩ (Observed host.motion q)

def failed (r : Driver.Return) : Bool :=
  (match r.status with | .exit n => n != 0 | _ => false) &&
    !r.timedOut && !r.oversized && r.output.isNone

def clean (r : Driver.Return) : Bool :=
  r.status == .exit 0 && !r.timedOut && !r.oversized

def atPath (r : Driver.Return) (path : String) :=
  !path.isEmpty && r.output.any (fun output => output.path == path)

-- Classify only completed captures here. A crash is never a diagnostic.
def Completed (host : Host) (p : Platform) (call : Call) (r : Driver.Return) :
    Decision → Prop
  | .rejected | .accepted _ .linkError => failed r
  | .accepted _ .checkOnly => clean r ∧ r.output = none
  | .accepted _ (.otherFile path) => clean r ∧ atPath r path
  | .accepted code (.executable path) =>
    clean r ∧ atPath r path ∧ ∃ image, r.product call = some image ∧ Linked host p code image

def responds (service : Service) (reply : Option Driver.Return) : Bool :=
  match service, reply with
  | .unavailable, none => true
  | .interrupted, some r => (r.timedOut || r.oversized) && r.output.isNone
  | .normal, some r => !r.timedOut && !r.oversized
  | _, _ => false

def Answer (host : Host) (p : Platform) (call : Call) (request : OdinRequest)
    (limits : External.Limits) (reply : Option Driver.Return) :=
  responds (request.service limits) reply ∧
  ∀ r, reply = some r → request.reports limits r.capture ∧
    (request.service limits = .normal → Completed host p call r request.decision)

-- Compare the independent reading and the installed service in both
-- directions. Dropping a supported job is a failure of the contract.
def Serves (host : Host) (p : Platform) (call : Call) :
    Option OdinRequest → Option External.Transaction → Prop
  | none, none => True
  | some request, some t => Checks request.decision t.check ∧
    ∀ n, let limits := External.limits p n
      t.reply limits = t.finish limits ∧ Answer host p call request limits (t.finish limits)
  | _, _ => False

-- The request and all file reads are identical. Correct construction
-- of the roots and call, including the flags, is a separate Thor duty.
def Odin (s : Specification) (w : World) :=
  ∀ p exe cwd (call : Call) roots disk, selected s p call.1 exe →
    Serves w.host p call (reading s p exe cwd call roots disk)
      (ThorShipReads.run (Surface.contents disk)
        (w.odin (kit p) exe (w.native (kit p) exe) cwd call roots))

-- Build availability depends solely on the independent source judgment.
-- Multiple conforming implementations may produce different executables.
def Cargo (s : Specification) (w : World) :=
  ∀ k files flags unit, s.resolve k files flags = some unit →
    ∃ image, w.cargo k files flags = some image

-- An OS cannot substitute bytes even outside the defined-execution
-- domain. Successful exec is owed for defined starts of built programs.
def Loader (host : Host) :=
  ∀ bytes files a x loaded, (host.launch bytes files a x).1 = some loaded → loaded = bytes

def Rust (s : Specification) (w : World) :=
  ∀ (a : Attempt) files flags unit image (x : Input) behavior,
    let k := kit a.platform
    s.resolve k files flags = some unit →
    s.rust k unit files a x = some behavior →
    w.cargo k files flags = some image →
    let loaded := w.host.launch image.bytes files a x
    loaded.1 = some image.bytes ∧ Progress w a.platform x loaded.2 ∧
      Realizes behavior (Runs w a.platform x loaded.2)

structure Laws (s : Specification) (w : World) : Prop where
  installation : w.site = s.site
  inherited : ∀ p word exe, selected s p word exe → w.native (kit p) exe = s.native (kit p) exe
  cargo : Cargo s w
  loader : Loader w.host
  rust : Rust s w
  odin : Odin s w

-- Separate obligations on the fixed specification, outside any
-- implication from Laws. An empty class of providers, an empty Rust
-- domain or a backend which can never build even one host entry cannot
-- discharge the eventual statement. No particular Thor input occurs here.
structure Live (s : Specification) : Prop where
  consistent : ∃ w, Laws s w
  rust : ∃ (a : Attempt), ∃ files flags unit x behavior,
    a.platform = s.site.baseline ∧
    s.resolve (kit a.platform) files flags = some unit ∧
    s.rust (kit a.platform) unit files a x = some behavior
  odin : let p := s.site.baseline
    ∃ exe cwd, ∃ (call : Call), ∃ disk roots request code path n args state,
      call.1 = defaultTool p ∧ selected s p call.1 exe ∧
      External.roots disk call = some roots ∧
      reading s p exe cwd call roots disk = some request ∧
      request.decision = .accepted code (.executable path) ∧
      request.service (External.limits p n) = .normal ∧
      code.accepts (.start args state)

-- The witness for consistency never selects the implementation on
-- which the conclusion must hold.
def Under (s : Specification) (goal : World → Prop) : Prop :=
  Live s ∧ ∀ w, Laws s w → goal w

end Production.Standard.Final.Boundary.Contracts
