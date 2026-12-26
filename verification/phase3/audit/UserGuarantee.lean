import P3RevisionObserver
import P3RustOperations
import P3OdinOperations

/- Audit 1. State the user requirements without importing the production
   proposition. Quantify over the original source judgments, never a chosen
   answer, a successful translation, a proof certificate or a cache hit. -/
namespace Production.Standard.Final.Audit
open PartC (Attempt Input Platform Target Context Observation Tree)
open Boundary Boundary.Contracts Provision
open ThorShipCall (Call)
set_option autoImplicit false

-- All permitted clients must be able to run. No extra observation is
-- allowed and no required alternative can disappear.
def Outcomes (b : Behavior) (y : Target) (i : Context) (runs : Observation → Prop) :=
  (∃ o, runs o) ∧
  (∀ o, runs o → b.may i (backMap y o)) ∧
  ∀ wanted, b.must i wanted → ∃ o, runs o ∧ backMap y o = wanted

def Translation (b : Behavior) (y : Target) (code : Program) :=
  code.abi = b.publicNames ∧ b.host y.hostTrace ∧
  ∀ i, b.permits i → code.accepts i ∧ Outcomes b y i (code.behavior i)

-- Ask the external language on the actual disk. A timeout or a link
-- error is insufficient, even with a correct intermediate representation.
def OdinAccepts (s : Specification) (p : Platform) (x : Input) (b : Behavior)
    (y : Target) (index : Nat) (cmd : Call) (disk : Tree) :=
  ∃ exe roots request code output,
    Contracts.selected s p cmd.1 exe ∧ External.roots disk cmd = some roots ∧
    reading s p exe x.cwd cmd roots disk = some request ∧
    request.service (External.limits p index) = .normal ∧
    request.decision = .accepted code output ∧ output ≠ .linkError ∧ Translation b y code

-- Standalone evaluation is on the files visible when the process
-- returns. Use the original options plus dependency directories only.
def Files (s : Specification) (t : Standard.Tools) (a : Attempt) (x : Input)
    (opt : Options) (b : Behavior) (y : Target) :=
  if x.argv.head? = some "transpile" then
    y.command = none ∧ y.launches = [] ∧
    ∃ receipt cmd, Native.ObservedFiles t.processor a x y receipt ∧
      y.settings = receipt.entry.prefix ++ opt.encode ∧
      ThorShipReads.run (Surface.contents receipt.visible)
        (Production.Odin.direct .collections a.platform (Start.root receipt.entry) opt) = some cmd ∧
      cmd.1 = opt.tool ∧ cmd.2.2 = [] ∧ OdinAccepts s a.platform x b y 0 cmd receipt.visible
  else
    ∃ previous cmd, y.command = some cmd ∧ y.launches = previous ++ [(cmd,y.files)] ∧
      cmd.1 = opt.tool ∧ OdinAccepts s a.platform x b y previous.length cmd y.files

def Image (t : Standard.Tools) (a : Attempt) (b : Behavior) (y : Target) (image : Native.Binary) :=
  ∀ args state, let i := Context.start args state
    b.permits i → Outcomes b y i (t.processor.execute a.platform image i)

-- State the meaning of the report separately from its rendering.
def Verdict (b : Behavior) (r : Native.Report) (n : Int) : Prop :=
  match r.verdict with
  | .safe => n = 0 ∧ r.trace = [] ∧ r.gaps = 0 ∧ Vetting.Safe b.memory
  | .unsafeCode => n = 3 ∧ Vetting.Failure b.memory r.trace
  | .undetermined => n = 0 ∧ r.trace = [] ∧ r.gaps > 0

-- Stage 1 checkpoint. A build hands the user an executable at return.
-- Test the same invocation at the physical exit, even if an earlier
-- publication was followed by private filesystem work.
def BuildAtReturn (w : World) (a : Attempt) (x : Input) (image : Artifact)
    (log : Native.Record) :=
  let initial := (boot w.host (Native.initial Revision.sources a x image.bytes)).2
  let executions := Runs w a.platform x initial
  (∃ trace, executions trace) ∧
  ∀ trace, executions trace →
    ∃ index frame, trace index = some frame ∧ frame.event = .exit 0 ∧
      ∀ binary ∈ log.published, External.imageAt frame.after.files binary.path = some binary

def Commands (t : Standard.Tools) (a : Attempt) (x : Input) (opt : Options)
    (b : Behavior) (y : Target) (log : Native.Record) (n : Int) :=
  ∀ c,
    (Client.Request x c .build →
      Client.Built a.platform x c opt.tool log n ∧ b.permits (Client.entry x c) ∧
      ∀ image ∈ log.published, Image t a b y image) ∧
    (Client.Request x c .run →
      Client.Ran a.platform x c opt.tool log n ∧ b.permits (Client.entry x c) ∧
      ∀ child ∈ log.children, Image t a b y child.image ∧ Client.Waits t.processor a x c log child) ∧
    (Client.Request x c .vet →
      log.vetting ∧ log.issued = false ∧ log.children = [] ∧ log.published = [] ∧
      ∃ report, log.reports = [report] ∧ Verdict b report n ∧
        (report.verdict = .safe → "-no-bounds-check" ∉ c.flags) ∧ Vetting.Replay.consistent c report)

-- One source interpretation, with just the compile-time ordering
-- freedom permitted by the language. All its readings are quantified.
def Means (src : Source) (env : Scope.Equipment) (p : Platform) (x : Input)
    (opt : Options) (b : Behavior) :=
  ∃ i r original, Scope.Entry env p x i ∧ src p x i r ∧ Result r (some (.valid original)) ∧
    opt = i.settings p ∧ b = {original with host := possibleLog src p x i original}

open Corrections in
def Edits (src : Source) (t : Standard.Tools) (a : Attempt) (x : Input)
    (opt : Options) (log : Native.Record) (n : Int) :=
  ∀ c, Argv.parse x.argv = some c →
    (log.sourceWrites ≠ [] →
      permits x c ∧ Bound a.platform x log.sourceWrites ∧
      ∃ plan, Explains log.sourceWrites plan ∧
        ∀ p args data cmd opts before,
          Argv.parse args = some cmd → cmd.entry = c.entry →
          let prior := {x with argv := args, stdin := data}
          Means src t.equipment p prior opts before →
          ∃ after, Means src t.equipment p (revised prior log.sourceWrites) opts after ∧
            Editing.Equivalent plan before after) ∧
    (edited x c →
      let after := revised x log.sourceWrites
      (∃ b, Means src t.equipment a.platform after opt b) ∧ Editing.Edited log n ∧
      ∀ later : Attempt, later.platform = a.platform → Schedule.Fair later.choices →
        ∃ out next status, Client.Exit t.processor later after (.done out) next status ∧
          next.sourceWrites = [] ∧ Editing.Edited next status)

def Valid (s : Specification) (src : Source) (t : Standard.Tools) (a : Attempt) (x : Input)
    (opt : Options) (b : Behavior) :=
  ∃ y log n, Client.Exit t.processor a x (.done y) log n ∧
    Files s t a x opt b y ∧ Commands t a x opt b y log n ∧ Edits src t a x opt log n

-- The checked command must refuse with an original cause. For invalid
-- input alone, generation may instead deliver independently rejected Odin.
def Invalid (t : Standard.Tools) (a : Attempt) (x : Input) (opt : Options) (c : Cause)
    (cs : List Cause) :=
  (∃ ds, Native.evaluate t.processor Revision.sources a
      (if x.argv.head? = some "transpile" then Production.paired x else x) = .refused ds ∧
    OriginalReport x ds ∧ ∃ n ∈ ds, cause n ∈ c::cs) ∧
  ((∃ ds, Native.evaluate t.processor Revision.sources a x = .refused ds ∧
       ds.map cause = c::cs ∧ OriginalReport x ds) ∨
   (generation x ∧ ∃ y, Native.evaluate t.processor Revision.sources a x = .done y ∧
      generationOnly y ∧ Direct t a x opt y none)) ∧
  (∀ cmd act, act ∈ [.build,.run,.vet] → Client.Request x cmd act →
    ∃ ds log n, Client.Exit t.processor a x (.refused ds) log n ∧
      Client.Refused log n ∧ log.sourceWrites = []) ∧
  ∀ cmd result log n, Argv.parse x.argv = some cmd →
    Client.Exit t.processor a x result log n → log.sourceWrites = []

def AtSource (s : Specification) (src : Source) (t : Standard.Tools)
    (a : Attempt) (x : Input) (i : Origins.Prepared) :=
  let p := a.platform
  (∃ r, src p x i r) ∧
  (∀ r, src p x i r → Grounded p x i r ∧ (∃ d, Result r d) ∧
    (∀ b, Result r (some (.valid b)) →
      Valid s src t a x (i.settings p) {b with host := possibleLog src p x i b}) ∧
    (∀ c cs, Result r (some (.invalid c cs)) → Invalid t a x (i.settings p) c cs)) ∧
  ∀ m c, src p x i (.elaborated m) → m.judges (.stopped (.reject c)) →
    ∃ first rest, Result (.elaborated m) (some (.invalid first rest))

end Production.Standard.Final.Audit

namespace Production.Standard.Final.Audit
open PartC (Attempt Input Platform Target)
open Boundary Boundary.Contracts Boundary.Correspondence Provision
set_option autoImplicit false

-- Observe edits independently of the implementation's attribution of
-- changes. A replacement and every original project entry must agree
-- with the promised revised project, even if no edit was necessary.
def EditsAtReturn (w : World) (a : Attempt) (x : Input) (image : Artifact)
    (i : Origins.Prepared) (log : Native.Record) (n : Int) :=
  let initial := (w.host.launch image.bytes (encode Revision.sources) a x).2
  let executions := Runs w a.platform x initial
  (∃ trace, executions trace) ∧
  ∀ trace, executions trace →
    ∃ index frame, trace index = some frame ∧ frame.event = .exit n ∧
      (∀ e ∈ log.sourceWrites,
        External.bytesAt frame.after.files (Origins.key e.dir e.file) = some e.updated) ∧
      ∀ e ∈ i.entries, ∃ data,
        Corrections.applyDisk log.sourceWrites x.source (.file e.dir e.name) = some (.data data) ∧
        External.bytesAt frame.after.files (Origins.key e.dir e.name) = some data

def Bad (src : Source) (env : Scope.Equipment) (p : Platform) (x : Input) :=
  ∃ i r c cs, Scope.Entry env p x i ∧ src p x i r ∧ Result r (some (.invalid c cs))

def Examples (src : Source) (env : Scope.Equipment) (base : Platform) :=
  (∀ name text, (name,text) = ("quad.thor",Pilot.source) ∨
    (name,text) = ("unused_block.thor",Witness.unused) →
    ∃ p x opt b, Witness.plain name text x ∧ Means src env p x opt b) ∧
  (∃ p x, Witness.plain "quad.thor" Pilot.forbidden x ∧ Bad src env p x) ∧
  ∃ a : Attempt, a.platform = base ∧ a.past = [] ∧ Schedule.Fair a.choices ∧
    ∀ act ∈ [ThorShipPlan.Action.build,.run,.vet], ∃ good bad c opts b,
      Client.Request good c act ∧ Client.Request bad c act ∧
      Means src env a.platform good opts b ∧ Bad src env a.platform bad

-- A single revision built by the real recipe, with no input selected
-- in advance. The auxiliary observations must preserve all visible traces.
def Invocation (s : Specification) (w : World) (mode : Deployment.Recipe)
    (o : Observer) (a : Attempt) (x : Input) (i : Origins.Prepared) :=
  let files := encode Revision.sources
  let k := kit a.platform
  let args := Deployment.arguments mode
  let machine := {w with cargo := fun kit disk logical =>
    if logical == Native.buildArgs then w.cargo kit disk args else none}
  let v := observed machine o
  let t := (reviewedStation (installation v)).tools
  ∃ unit behavior image,
    s.resolve k files args = some unit ∧ unit.root = "rust/src/main.rs" ∧
    (∀ f ∈ files, External.bytesAt unit.files f.1 = some f.2) ∧
    s.rust k unit files a x = some behavior ∧ w.cargo k files args = some image ∧
    (w.host.launch image.bytes files a x).1 = some image.bytes ∧
    (∀ tr, Runs w a.platform x (w.host.launch image.bytes files a x).2 tr ↔
      Runs v a.platform x (v.host.launch image.bytes files a x).2 tr) ∧
    AtSource s (reviewedSource s.native) t a x i ∧
    ∀ cmd y log n, Argv.parse x.argv = some cmd →
      Client.Exit t.processor a x (.done y) log n →
      (Client.Request x cmd .build → n = 0 → BuildAtReturn w a x image log) ∧
      (Corrections.permits x cmd → EditsAtReturn w a x image i log n)

noncomputable def services (d : Deployment.Installation) (rust : RustOps.Language)
    (odin : OdinOps.Language) (mode : Deployment.Recipe) : Specification :=
  ⟨Deployment.site d,odin.native,
   fun k fs args => if args == Deployment.arguments mode then RustOps.resolve rust k fs args else none,
   RustOps.execution rust,OdinOps.read odin⟩

def Guarantee (d : Deployment.Installation) (rust : RustOps.Language) (odin : OdinOps.Language) :=
  ∃ o : Observer, ∀ mode,
    let s := services d rust odin mode
    Live s ∧ ∀ w, Laws s w →
      Examples (reviewedSource odin.native) (equipment w) s.site.baseline ∧
      ∀ (a : Attempt) x i, Schedule.Fair a.choices → Scope.Entry (equipment w) a.platform x i →
        Invocation s w mode o a x i

end Production.Standard.Final.Audit
