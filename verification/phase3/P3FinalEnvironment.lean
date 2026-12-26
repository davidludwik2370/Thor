import P3FinalShipped

/- External semantics for the statement, not an implementation of Rust.
   The interpretations are fixed independently of the Thor revision.
   Building, loading, defined execution and agreement of Thor-specific
   observation points are obligations of the revision. -/
namespace Production.Standard.Final.Boundary
open PartC (Platform Tree Attempt Input)
open Provision Provision.Process
open ThorInput (Bytes)
set_option autoImplicit false

-- Preserve paths, order, line endings and every UTF-8 byte.
def encode (files : Revision.SourceTree) : Tree :=
  files.map fun (path, text) => (path, text.toUTF8.data.toList.map UInt8.toNat)

-- Observe the current operation and physical data, never its correctness.
-- Use the same protocol observation points on each side, never one
-- step per CPU instruction. Finite silent stretches are collapsed,
-- silent divergence remains an infinite sequence of internal steps.
structure ProcessView where
  State : Type
  files : State → Tree
  stdout : State → Bytes
  current : State → External.Signal
  resume : State → External.Resume → State

structure Rust where
  view : ProcessView
  -- None means outside defined Rust semantics, not nontermination.
  start : Kit → Tree → List String → Attempt → Input → Option view.State

structure Host where
  view : ProcessView
  -- The loader reports the bytes selected at exec, separately from the
  -- requested image. On failed exec it reports none and the failure state.
  launch : Bytes → Tree → Attempt → Input → Option Bytes × view.State
  application : Platform → Native.Binary → PartC.Context → view.State
  motion : Dynamics view.State

structure World where
  site : External.Site
  native : Inherited
  odin : External.OdinTool
  cargo : Kit → Tree → List String → Option Artifact
  host : Host

def tools (w : World) : External.Tools where
  native := w.native
  odin := w.odin
  cargo k files args := w.cargo k (encode files) args

def boot (h : Host) (j : Native.Invocation) :=
  h.launch j.executable (encode j.installation) j.attempt
    ⟨j.cwd,j.args,j.overlays,j.stdin,j.input⟩

def machine (h : Host) : External.Machine where
  State := h.view.State
  load
    | .compiler j => (boot h j).2
    | .application p image ctx => h.application p image ctx
  current := h.view.current
  advance := h.view.resume
  files := h.view.files
  stdout := h.view.stdout
  child := h.motion

def installation (w : World) : Final.Installation :=
  ⟨w.site, tools w, machine w.host⟩

-- Quantify only over continuations of the current operation. In
-- particular neither terminal states nor invalid replies have successors.
def accepts (op : External.Signal) (reply : External.Resume) : Bool :=
  match op with
  | .cache .. => (reply matches .cache _)
  | .invoke _ => (reply matches .tool _)
  | .spawn _ => (reply matches .wait _)
  | .internal | .prepare _ | .discard | .host _ | .notice _ | .vet _
  | .write .. | .publish _ | .issue => (reply matches .next)
  | .exit _ | .fault _ => false

def SameProcess (l r : ProcessView) (start : l.State) (loaded : r.State) : Prop :=
  ∃ relate : l.State → r.State → Prop, relate start loaded ∧
    ∀ x y, relate x y →
      l.files x = r.files y ∧ l.stdout x = r.stdout y ∧
      l.current x = r.current y ∧
      ∀ reply, accepts (l.current x) reply → relate (l.resume x reply) (r.resume y reply)

-- Apply the inherited Odin contract to the actual native product. Only
-- ordinary executable builds request host execution. Native rejections,
-- link failures, missing replies and non-host products need no such run.
def OdinLaw (w : World) : Prop :=
  ∀ (p : Platform) exe cwd (call : ThorShipCall.Call) disk root t n r,
    (External.registry w.site.equipment).available (kit p) call.1 exe →
    Launch.entry call = some root →
    ThorShipReads.run (Production.Surface.contents disk)
      (ThorShipReads.bind (Production.Start.select root)
        (External.transaction (tools w) exe p cwd call)) = some t →
    t.finish (External.limits p n) = some r →
    t.reply (External.limits p n) = some r ∧
    ∀ code image, t.check = .accepted code →
      Client.ordinary ⟨.build,".",[],call.2.1,[]⟩ → r.product call = some image →
      ∀ args state, let ctx := PartC.Context.start args state
        let runs := Observed w.host.motion (w.host.application p image ctx)
        code.accepts ctx →
          (∃ o, runs o) ∧
          (∀ o, runs o → code.behavior ctx o) ∧
          ∀ o, code.requiredChoices ctx o → runs o

def build (w : World) (p : Platform) :=
  w.cargo (kit p) (encode Revision.sources) Native.buildArgs

-- The following are goals, never admissibility conditions on a world.
-- No project must have been successfully classified to trigger them.
def equipment (w : World) := (reviewedStation (installation w)).tools.equipment

structure Contact (rust : Rust) (w : World) : Prop where
  built : ∀ p, p = w.site.baseline ∨ (∃ profile, equipment w p profile) →
    ∃ image, build w p = some image
  loaded : ∀ (a : Attempt) x i image, Schedule.Fair a.choices →
    Scope.Entry (equipment w) a.platform x i →
    build w a.platform = some image →
    (boot w.host (Native.initial Revision.sources a x image.bytes)).1 = some image.bytes
  defined : ∀ (a : Attempt) x i, Schedule.Fair a.choices →
    Scope.Entry (equipment w) a.platform x i →
    ∃ q, rust.start (kit a.platform) (encode Revision.sources) Native.buildArgs a x = some q
  -- Rust correctness does not by itself promise a trace of internal
  -- Thor events (for instance vet evidence). Establish this relation
  -- for this revision, with the exact image, request and replies.
  observed : ∀ (a : Attempt) x i image q, Schedule.Fair a.choices →
    Scope.Entry (equipment w) a.platform x i →
    build w a.platform = some image →
    rust.start (kit a.platform) (encode Revision.sources) Native.buildArgs a x = some q →
    SameProcess rust.view w.host.view q
      (boot w.host (Native.initial Revision.sources a x image.bytes)).2

end Production.Standard.Final.Boundary
