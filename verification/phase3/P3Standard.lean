import P3Exact
import P3Client
import P3EditSyntax

/- The statement against an independently fixed language standard.
   No operational representation, compiler state, cache history, parser,
   success predicate or fuel appears in the *source* expectation. In
   particular the premises of the main implication do not require the
   model to have obtained a result. Proving that it does is separate work. -/
namespace Production.Standard
open PartC
set_option autoImplicit false

structure Behavior where
  publicNames : Public
  permits : Context → Prop
  may : Context → Observation → Prop
  must : Context → Observation → Prop
  host : List Effect → Prop
  -- Includes operations internal to main and its callees. A successful
  -- final observation alone cannot justify an absence of bad accesses.
  memory : Vetting.Source

inductive Decision where
  | valid (meaning : Behavior)
  | invalid (first : Cause) (rest : List Cause)

-- A partial function on raw environments, total on the specified domain.
-- The gap between this domain and the model's is a proof obligation in
-- BOTH directions. None cannot stand for an incomplete model result.
abbrev Book := Platform → Input → Option (Options × Decision)

-- The native interpretation is an input to the claim. Never quantify
-- existentially over the build system, processor, Odin or path policy.
structure Tools where
  processor : Native.Processor
  odin : Odin.Engine
  equipment : Scope.Equipment

-- A single policy for every reviewed tool and invocation. Bare Odin
-- remains a test control in the inner model, never a movable premise.
def Tools.paths (_ : Tools) := Odin.Paths.collections

def Tools.spec (t : Tools) (rules : Locals.Rules) : Origins.Specification :=
  ⟨rules,t.odin,t.paths,t.equipment⟩

-- Exact comparison of extensional specifications. The set of permitted
-- choices can be much larger than the set which must remain possible.
def meaning (s : Program) (mem : Vetting.Source) : Behavior :=
  ⟨s.abi,s.accepts,s.behavior,s.requiredChoices,s.hostEffects,mem⟩

def describes (b : Behavior) (program : Program) :=
  b.publicNames = program.abi ∧
  (∀ i, b.permits i ↔ program.accepts i) ∧
  (∀ i, b.permits i → ∀ o, b.may i o ↔ program.behavior i o) ∧
  (∀ i, b.permits i → ∀ o, b.must i o ↔ program.requiredChoices i o) ∧
  ∀ es, b.host es ↔ program.hostEffects es

theorem own (s : Program) (mem) : describes (meaning s mem) s :=
  ⟨rfl,fun _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ => Iff.rfl⟩

-- A constructive lower bound on the reference itself. No caller has to
-- supply a validity hypothesis for these programs. They have one local
-- per leaf scope, no reads of it, no aliasing, and no host or external
-- effects. A node contains both source arms, including the skipped arm.
namespace Literal

inductive Binding where
  | inferred | explicitInt | fixed | fixedInt
  deriving DecidableEq

def marker : Binding → String
  | .inferred => ":="
  | .explicitInt => ": int ="
  | .fixed => ":>"
  | .fixedInt => ": int >"

inductive Block where
  | localInt (kind : Binding) (digit : Fin 10)
  | whenTrue (body : Block)
  | branch (select : Bool) (yes no : Block)

def body : Block → String
  | .localInt k d => "value " ++ marker k ++ " " ++ toString d.val
  | .whenTrue b => "if true { " ++ body b ++ " }"
  | .branch c a b => "if " ++ toString c ++ " { " ++ body a ++ " } else { " ++ body b ++ " }"

def source (b : Block) := "package main\nmain :: proc() { " ++ body b ++ " }\n"

def initial : Shared := ⟨[],[],[],[],[],[]⟩
def start := Context.start [] initial
def result := Observation.finite [] (.returned []) initial

-- Exclude platform-specific names, non-default diagnostics, overlays
-- with different bytes and flags promoting unused warnings to errors.
-- This uses only entry selection. There is no assumed parse, accepted
-- judgment, source execution, host termination or successful translation.
def Request (env : Scope.Equipment) (p : Platform) (x : Input) (b : Block) :=
  ∃ input name, Scope.Entry env p x input ∧ name ∈ ["main.thor","unused_block.thor"] ∧
    (x.argv = ["transpile",name] ∨ x.argv = ["check",name]) ∧ x.overlays = [] ∧ x.stdin = [] ∧
    input.root = .single x.cwd name ∧
    input.entries = [⟨x.cwd,name,ThorFrontResolve.spelling (source b)⟩]

-- A literal-only main cannot inspect arguments, consume stdin, or
-- perform an invalid access. Matching only the empty startup would
-- allow a failure on another input to justify an unsafe verdict.
structure Expected (b : Behavior) : Prop where
  startup : ∀ args (stdin : ThorInput.Bytes), Scope.bytes stdin →
    let state := {initial with external := stdin}
    b.permits (.start args state) ∧
    ∀ o, b.may (.start args state) o ↔ o = .finite [] (.returned []) state
  host : ∀ es, b.host es ↔ es = []
  safe : Vetting.Safe b.memory

theorem Expected.basic {b} (expected : Expected b) :
    b.permits start ∧ (∀ es, b.host es → es = []) ∧ ∀ o, b.may start o → o = result := by
  obtain ⟨allowed,exactRun⟩ := expected.startup [] [] (by simp [Scope.bytes])
  exact ⟨allowed,fun es => (expected.host es).mp,fun o => (exactRun o).mp⟩

def Rule (book : Book) (env : Scope.Equipment) :=
  ∀ p x body, Request env p x body → ∃ opt b, book p x = some (opt,.valid b) ∧ Expected b

end Literal

-- An independent source specification may give any equivalent operational
-- implementation. It may not change a context, allowed behavior or
-- obligation, or even the settings of an invalid generation request.
structure Adequate (book : Book) (s : Origins.Specification) : Prop where
  literals : Literal.Rule book s.equipment
  domain : ∀ p x, s.resources p x ↔ (book p x).isSome
  settings : ∀ p x opt d, book p x = some (opt,d) →
    Origins.configuration s.thor p x = some opt
  valid : ∀ p x opt b, book p x = some (opt,.valid b) →
    ∃ src, Origins.classify s.thor p x = .accepts src ∧ describes b src
  invalid : ∀ p x opt c cs, book p x = some (opt,.invalid c cs) →
    Origins.classify s.thor p x = .rejects c cs

-- User-visible meaning of one artifact. Every permitted call must have
-- a run even in the absence of any required choices. Filtering native
-- failures, silent divergence or traps out of the quantifier is forbidden.
structure Preserved (b : Behavior) (code : Program) (y : Target) : Prop where
  abi : code.abi = b.publicNames
  host : b.host y.hostTrace
  entry : ∀ i, b.permits i → code.accepts i
  progress : ∀ i, b.permits i → ∃ o, code.behavior i o
  safety : ∀ i, b.permits i → ∀ o, code.behavior i o → b.may i (backMap y o)
  required : ∀ i, b.permits i → ∀ o, b.must i o →
    ∃ native, code.behavior i native ∧ backMap y native = o

theorem transport {b src dst y} (same : describes b src) (ok : Execution.Same src dst y) :
    Preserved b dst y where
  abi := ok.publicNames.trans same.1.symm
  host := (same.2.2.2.2 _).mpr ok.host
  entry i h := ok.contexts i ((same.2.1 i).mp h)
  progress i h := acceptedRuns dst i (ok.contexts i ((same.2.1 i).mp h))
  safety i h o run := (same.2.2.1 i h _).mpr (ok.runs i ((same.2.1 i).mp h) o run)
  required i h o need := ok.obligations i ((same.2.1 i).mp h) o ((same.2.2.2.1 i h o).mp need)

def Direct (t : Tools) (a : Attempt) (x : Input) (opt : Options) (y : Target)
    (result : Option Program) :=
  ∃ receipt files cmd, Native.ObservedFiles t.processor a x y receipt ∧
    y.settings = receipt.entry.prefix ++ opt.encode ∧
    Start.Complete receipt.visible (Start.root receipt.entry) files ∧
    ThorShipReads.run (Surface.contents receipt.visible)
      (Odin.direct t.paths a.platform (Start.root receipt.entry) opt) = some cmd ∧
    cmd.1 = opt.tool ∧ cmd.2.2 = [] ∧
    ThorShipReads.run (Surface.contents receipt.visible)
      (t.odin a.platform x.cwd cmd files) = some result

def Checked (t : Tools) (a : Attempt) (x : Input) (y : Target) (dst : Program) :=
  ∃ cmd r earlier files, y.command = some cmd ∧ y.launches = earlier ++ [(cmd,y.files)] ∧
    Launch.entry cmd = some r ∧ Start.Complete y.files r files ∧
    ThorShipReads.run (Surface.contents y.files) (t.odin a.platform x.cwd cmd files) =
      some (some dst)

def Output (t : Tools) (a : Attempt) (x : Input) (opt : Options) (b : Behavior) :=
  ∃ y dst, Native.evaluate t.processor Revision.sources a x = .done y ∧
    Preserved b dst y ∧
    (generation x → generationOnly y ∧ Direct t a x opt y (some dst)) ∧
    (¬generation x → Checked t a x y dst)

def OriginalReport (x : Input) (ds : List Notice) :=
  ∀ n ∈ ds, n.message ≠ "" ∧ Origins.Original x n.primary ∧
    ∀ k ∈ n.related, Origins.Original x k

def Refusal (t : Tools) (a : Attempt) (x : Input) (opt : Options) (c : Cause) (cs : List Cause) :=
  (∃ ds, Native.evaluate t.processor Revision.sources a
      (if x.argv.head? = some "transpile" then paired x else x) = .refused ds ∧
    OriginalReport x ds ∧ ∃ n ∈ ds, cause n ∈ c::cs) ∧
  ((∃ ds, Native.evaluate t.processor Revision.sources a x = .refused ds ∧
       ds.map cause = c::cs ∧ OriginalReport x ds) ∨
   (generation x ∧ ∃ y, Native.evaluate t.processor Revision.sources a x = .done y ∧
      generationOnly y ∧ Direct t a x opt y none))

def Example (book : Book) (name text : String) :=
  ∃ p x opts b shared, Witness.plain name text x ∧ book p x = some (opts,.valid b) ∧
    b.permits (.start [] shared) ∧ ∃ opt' b', book p (paired x) = some (opt',.valid b')

-- For every nested literal program, prove direct acceptance and actual
-- behavior without a separate premise of source validity or termination.
def OrdinaryLiteral (t : Tools) (a : Attempt) (x : Input) :=
  ∃ (y : Target) (dst : Program), Native.evaluate t.processor Revision.sources a x = .done y ∧
    y.hostTrace = [] ∧ dst.accepts Literal.start ∧
    (∃ o, dst.behavior Literal.start o) ∧
    (∀ o, dst.behavior Literal.start o → backMap y o = Literal.result) ∧
    (generation x → generationOnly y ∧ ∃ opt, Direct t a x opt y (some dst)) ∧
    (¬generation x → Checked t a x y dst)

-- Independent machine meaning for the exact linked bytes. Retain every
-- required choice and rule out vacuous agreement by an unexecutable file.
-- Executable entry is startup. Import clients of unexported procedures
-- use the generated Odin package, covered separately by Preserved.
def Executable (t : Tools) (a : Attempt) (b : Behavior) (y : Target) (image : Native.Binary) :=
  ∀ args state, let i := Context.start args state
    b.permits i →
    (∃ o, t.processor.execute a.platform image i o) ∧
    (∀ o, t.processor.execute a.platform image i o → b.may i (backMap y o)) ∧
    ∀ o, b.must i o → ∃ native, t.processor.execute a.platform image i native ∧ backMap y native = o

theorem binaryMeaning {t : Tools} {a : Attempt} {b y image program} (ok : Preserved b program y)
    (linked : ∀ i, program.accepts i → ∀ o,
      t.processor.execute a.platform image i o ↔ program.behavior i o) : Executable t a b y image := by
  intro args state i permitted
  have law := linked i (ok.entry i permitted)
  obtain ⟨o,ran⟩ := ok.progress i permitted
  refine ⟨⟨o,(law o).mpr ran⟩,fun o h => ok.safety i permitted o ((law o).mp h),?_⟩
  intro wanted need
  obtain ⟨native,h,same⟩ := ok.required i permitted wanted need
  exact ⟨native,(law native).mpr h,same⟩

def Build (t : Tools) (a : Attempt) (x : Input) (b : Behavior) (c : Argv.Command)
    (tool : String) (y : Target) (log : Native.Record) (n : Int) :=
  Client.Built a.platform x c tool log n ∧ b.permits (Client.entry x c) ∧
  ∀ image ∈ log.published, Executable t a b y image

def Run (t : Tools) (a : Attempt) (x : Input) (b : Behavior) (c : Argv.Command)
    (tool : String) (y : Target) (log : Native.Record) (n : Int) :=
  Client.Ran a.platform x c tool log n ∧ b.permits (Client.entry x c) ∧
  ∀ child ∈ log.children, Executable t a b y child.image ∧ Client.Waits t.processor a x c log child

-- Command duties constrain the external observations of the same
-- successful delivery. They cannot replace a semantic preservation proof.
def Delivered (t : Tools) (a : Attempt) (x : Input) (b : Behavior)
    (post : Target → Native.Record → Int → Prop) :=
  ∃ y dst log status, Native.evaluate t.processor Revision.sources a x = .done y ∧
    Preserved b dst y ∧ Checked t a x y dst ∧
    Client.Exit t.processor a x (.done y) log status ∧ post y log status

def Rejected (t : Tools) (a : Attempt) (x : Input) :=
  ∃ ds log status, Native.evaluate t.processor Revision.sources a x = .refused ds ∧
    OriginalReport x ds ∧ Client.Exit t.processor a x (.refused ds) log status ∧
    Client.Refused log status

namespace Editing
open Corrections

-- Observations include nontermination, externally visible bytes, host
-- work and the public interface. A diagnostic location may move with a
-- token. The bytes a program prints about its own location may not.
def Equivalent (plan : Script) (left right : Behavior) : Prop :=
  left.publicNames = right.publicNames ∧ left.permits = right.permits ∧
  left.host = right.host ∧
  (∀ i, left.permits i → ∀ o,
    (right.may i o ↔ ∃ q, left.may i q ∧ rebase plan q = o) ∧
    (right.must i o ↔ ∃ q, left.must i q ∧ rebase plan q = o)) ∧
  (Vetting.Safe left.memory ↔ Vetting.Safe right.memory) ∧
  (∀ trace, Vetting.Failure right.memory trace ↔
    ∃ prior, Vetting.Failure left.memory prior ∧ prior.map (moved plan) = trace)

-- Changing a target, a debug flag, a compile-time definition or the
-- entry command is allowed. The source store and project stay fixed.
-- Preserve every previously valid program, without assuming success
-- of any compilation or of the edited reference.
def Across (book : Book) (x : Input) (c : Argv.Command) (ws : Batch) (plan : Script) :=
  ∀ p args data cmd opts b,
    Argv.parse args = some cmd → cmd.entry = c.entry →
    book p {x with argv := args, stdin := data} = some (opts,.valid b) →
    ∃ after, book p (revised {x with argv := args, stdin := data} ws) = some (opts,.valid after) ∧
      Equivalent plan b after

-- Applying corrections suppresses the memory verdict, even when the
-- patch is empty. An earlier verdict would describe the wrong snapshot.
def Edited (log : Native.Record) (n : Int) :=
  n = 0 ∧ log.vetting ∧ log.issued = false ∧ log.children = [] ∧
    log.published = [] ∧ log.reports = []

-- Require actual termination of a fresh apply. A second refusal or an
-- endless run cannot vacuously establish that the first batch was final.
def Stable (t : Tools) (p : Platform) (x : Input) :=
  ∀ later : Attempt, later.platform = p → Schedule.Fair later.choices →
    ∃ out log n, Client.Exit t.processor later x (.done out) log n ∧
      log.sourceWrites = [] ∧ Edited log n

-- The same observed file contents witness the semantic preservation,
-- the absence of a stale verdict and the second invocation. Plain commands, refusals,
-- denied confirmations and non-vet commands cannot write user sources.
def Policy (book : Book) (t : Tools) (a : Attempt) (x : Input) (c : Argv.Command)
    (opts : Options) (d : Decision) (r : Answer Target) (log : Native.Record) (n : Int) :=
  (log.sourceWrites ≠ [] →
    permits x c ∧ Bound a.platform x log.sourceWrites ∧
    ∃ before y plan, d = .valid before ∧ r = .done y ∧ Explains log.sourceWrites plan ∧
      Across book x c log.sourceWrites plan) ∧
  (edited x c → ∀ b, d = .valid b →
    ∃ y after, r = .done y ∧
      book a.platform (revised x log.sourceWrites) = some (opts,.valid after) ∧
      Edited log n ∧ Stable t a.platform (revised x log.sourceWrites))

end Editing

structure CommandLaws (book : Book) (t : Tools) : Prop where
  build : ∀ a x opts b c y log n, Schedule.Fair a.choices → book a.platform x = some (opts,.valid b) →
    Client.Request x c .build → Client.Exit t.processor a x (.done y) log n →
    Build t a x b c opts.tool y log n
  run : ∀ a x opts b c y log n, Schedule.Fair a.choices → book a.platform x = some (opts,.valid b) →
    Client.Request x c .run → Client.Exit t.processor a x (.done y) log n →
    Run t a x b c opts.tool y log n
  vet : ∀ a x opts b c y log n, Schedule.Fair a.choices → book a.platform x = some (opts,.valid b) →
    Client.Request x c .vet → Client.Exit t.processor a x (.done y) log n →
    Client.Vetted b.memory c log n
  reject : ∀ a x opts d ds c action ns, Schedule.Fair a.choices →
    book a.platform x = some (opts,.invalid d ds) → action ∈ [.build,.run,.vet] →
    Client.Request x c action → Native.evaluate t.processor Revision.sources a x = .refused ns →
    ∃ log n, Client.Exit t.processor a x (.refused ns) log n ∧ Client.Refused log n
  rewrites : ∀ a x c opts d r log n, Schedule.Fair a.choices →
    book a.platform x = some (opts,d) → Argv.parse x.argv = some c →
    Client.Exit t.processor a x r log n → Editing.Policy book t a x c opts d r log n

structure Correct (book : Book) (tools : Tools) : Prop where
  valid : ∀ a x opts b, Schedule.Fair a.choices → book a.platform x = some (opts,.valid b) →
    Output tools a x opts b
  invalid : ∀ a x opts c cs, Schedule.Fair a.choices → book a.platform x = some (opts,.invalid c cs) →
    Refusal tools a x opts c cs
  build : ∀ a x opts b c, Schedule.Fair a.choices → book a.platform x = some (opts,.valid b) →
    Client.Request x c .build → Delivered tools a x b (Build tools a x b c opts.tool)
  run : ∀ a x opts b c, Schedule.Fair a.choices → book a.platform x = some (opts,.valid b) →
    Client.Request x c .run → Delivered tools a x b (Run tools a x b c opts.tool)
  vet : ∀ a x opts b c, Schedule.Fair a.choices → book a.platform x = some (opts,.valid b) →
    Client.Request x c .vet → Delivered tools a x b (fun _ => Client.Vetted b.memory c)
  rejected : ∀ a x opts d ds c act, Schedule.Fair a.choices → book a.platform x = some (opts,.invalid d ds) →
    act ∈ [.build,.run,.vet] → Client.Request x c act → Rejected tools a x
  edits : ∀ a x c opts d r log n, Schedule.Fair a.choices →
    book a.platform x = some (opts,d) → Argv.parse x.argv = some c →
    Client.Exit tools.processor a x r log n → Editing.Policy book tools a x c opts d r log n
  locals : ∀ a x body, Schedule.Fair a.choices → Literal.Request tools.equipment a.platform x body →
    OrdinaryLiteral tools a x
  ordinary : Example book "quad.thor" Pilot.source
  warning : Example book "unused_block.thor" Witness.unused
  mandatory : ∃ p x opts c cs, Witness.plain "quad.thor" Pilot.forbidden x ∧
    book p x = some (opts,.invalid c cs) ∧
    ∃ opt' c' cs', book p (paired x) = some (opt',.invalid c' cs')

end Production.Standard
