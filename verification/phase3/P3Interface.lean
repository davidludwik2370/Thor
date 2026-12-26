import P3Revision
import P3Commands
import P3Rank
import P3Cut
import P3Extraction
import P3Surface

/- Construction shared by the five pass proofs. Data only. No member
   is a correctness certificate. The parameters remain explicit until
   the individual readers and execution semantics have been supplied. -/
namespace Production
open PartC
set_option autoImplicit false

structure Image where
  files : Tree
  settings : List String

def imageOf (t : Target) : Image := ⟨t.files,t.settings⟩

structure Interface where
  source : ReadingOf Input
  originals : Platform → Input → Tree
  reader : Surface.Reader
  resources : Platform → Input → Prop
  scheduling : Attempt → Prop

def Interface.target (s : Interface) (p : Platform) (img : Image) :=
  Surface.parse s.reader p img.files img.settings

def Interface.raw (s : Interface) := meaning s.source s.originals
def Interface.rawOdin (s : Interface) := output fun p t => s.target p (imageOf t)

-- A source map may translate a reported location after execution.
-- It has no say in validity, visible effects, values, choices, ABI,
-- whether a caller can enter the code, or even the reason for a trap.
def backMap (t : Target) : Observation → Observation
  | .finite es (.trapped loc reason) state =>
    .finite es (.trapped ((t.origins.lookup loc).getD loc) reason) state
  | out => out

def translated (t : Target) (runs : Observation → Prop) (out : Observation) :=
  ∃ original, runs original ∧ backMap t original = out

def Interface.odin (s : Interface) : Language Target :=
  {s.rawOdin with
    observes := fun p t i => translated t (s.rawOdin.observes p t i)
    required := fun p t i => translated t (s.rawOdin.required p t i)}

theorem finalImage (s : Interface) : FinalLanguage s.odin := by
  have h : FinalLanguage s.rawOdin := outputFinal _
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro p t i valid permitted
    obtain ⟨o,run⟩ := h.2.2.1 p t i valid permitted
    exact ⟨_,o,run,rfl⟩
  · rintro p t i o valid permitted ⟨original,required,eq⟩
    exact ⟨original,h.2.2.2 p t i _ valid permitted required,eq⟩

theorem noMap {t : Target} (empty : t.origins = []) (o : Observation) :
    backMap t o = o := by
  cases o with
  | finite es reason state => cases reason <;> simp [backMap,empty]
  | _ => rfl

theorem restoreOnly (t es loc msg state) :
    ∃ loc', backMap t (.finite es (.trapped loc msg) state) =
      .finite es (.trapped loc' msg) state := ⟨_,rfl⟩

-- Reading an image for validity is independent of the compiler's status,
-- invocation log, selected diagnostics and cache verdict. A failed image
-- cannot be made valid by replacing the command with a checked command.
theorem imageAccepted (s : Interface) (p t) :
    s.odin.valid p t ↔ ∃ code, s.target p (imageOf t) = some code := by
  change s.rawOdin.valid p t ↔ _
  unfold Interface.rawOdin output meaning deliveredProgram
  cases eq : s.target p (imageOf t) <;> simp [eq,Reading.accepted]

theorem launchIndependent (s : Interface) (p t u) (same : imageOf t = imageOf u) :
    s.odin.valid p t ↔ s.odin.valid p u := by rw [imageAccepted,imageAccepted,same]

theorem sourceMapCannotAccept (s : Interface) (p t) (other : List (Site × Site)) :
    s.odin.valid p {t with origins := other} ↔ s.odin.valid p t := Iff.rfl

def Interface.boundary (s : Interface) (run : Pass Input Target) : Boundary where
  thor := byCommand s.raw
  odin := s.odin
  admitted a x := s.resources a.platform x ∧ s.scheduling a
  native := run
  originals := s.originals
  appropriate := appropriate s.source

def Coherent (s : Interface) :=
  ∀ p x, s.resources p x →
    match s.source p x with
    | .outside => False
    | .rejects err more => ∀ c ∈ err::more, inside (s.originals p x) c.location ∧
        ∀ r ∈ c.related, inside (s.originals p x) r
    | .accepts program =>
      (∀ i o, program.requiredChoices i o → program.accepts i ∧ program.behavior i o) ∧
      (∃ h, program.hostEffects h)

theorem totalReading {s : Interface} (h : Coherent s) {p x} (ok : s.resources p x) :
    s.raw.valid p x ∨ s.raw.rejects p x := by
  have classified := h p x ok
  unfold Interface.raw meaning
  cases q : s.source p x <;> simp [q,Reading.accepted,Reading.errors] at *

structure Stages where
  load : Machine Input Snapshot Selection
  inspect : Machine Snapshot Typed Front
  lower : Machine Typed Lowered Rewrite
  emit : Machine Lowered Bundle Emit
  send : Machine Bundle Target Send

structure Development where
  contract : Interface
  machine : Native.Processor
  codec : Extraction.Codec
  stages : Stages

namespace Development
variable (d : Development)
noncomputable def boundary := d.contract.boundary (Native.evaluate d.machine Revision.sources)
noncomputable def service := Extraction.service d.machine d.codec

-- The only independent language readings are those of raw source and
-- emitted Odin. Derive each intermediate obligation from the previous
-- one and the actual machine transition. There is no intermediate reader
-- or user choice of which requests can reach the next stage.
noncomputable def compiler : Compiler :=
  let source := byCommand d.contract.raw
  let start : Domain Input := fun a x => d.contract.resources a.platform x ∧ d.contract.scheduling a
  let load := execute d.stages.load
  let resolved := execute d.stages.inspect
  let translate := execute d.stages.lower
  let selected := Cut.language start source load
  let loaded := afterPass start load
  let typed := Cut.language loaded selected resolved
  let checked := afterPass loaded resolved
  let lowered := Cut.language checked typed translate
  let planned := afterPass checked translate
  let bundle := Cut.language planned lowered (execute d.stages.emit)
  { source := source
    odin := d.contract.odin
    resource := d.contract.resources
    schedule := d.contract.scheduling
    snapshot := selected
    typed := typed
    lowered := lowered
    bundle := bundle
    load := d.stages.load
    inspect := d.stages.inspect
    lower := d.stages.lower
    emit := d.stages.emit
    send := d.stages.send
    ordinary := Native.evaluate d.machine Revision.sources }

noncomputable def inductionPlan : Strategy d.compiler :=
  strategy d.compiler d.service.plan

-- Every possible program counter is quantified, including those that
-- signal errors or delegate. The classification is on the step source.
def Branches {X Y K : Type} (m : Machine X Y K) (scope : Domain X) (src : Language X)
    (dst : Language Y) :=
  ∀ k, AdvancesFinish m scope src k ∧ TerminalSound m scope src dst k

structure Correspondence : Prop where
  load : Branches d.compiler.load d.compiler.allowed d.compiler.source d.compiler.snapshot
  inspect : Branches d.compiler.inspect d.compiler.loaded d.compiler.snapshot d.compiler.typed
  lower : Branches d.compiler.lower d.compiler.checked d.compiler.typed d.compiler.lowered
  emit : Branches d.compiler.emit d.compiler.planned d.compiler.lowered d.compiler.bundle
  send : Branches d.compiler.send d.compiler.written d.compiler.bundle d.compiler.odin
  provenance : ∀ a x, demanded d.compiler.allowed d.compiler.source a x →
    d.service.provenance a x
  isolated : Isolated d.compiler d.service.plan
  observed : ∀ a x, demanded d.compiler.allowed d.compiler.source a x →
    Extraction.Accounted d.machine d.codec a x
  positive : ∃ a x i, d.boundary.admitted a x ∧ d.boundary.thor.valid a.platform x ∧
     d.boundary.thor.permits a.platform x i
  negative : ∃ a x, d.boundary.admitted a x ∧ d.boundary.thor.rejects a.platform x

theorem ground (h : d.Correspondence) : Ground d.boundary d.compiler where
  source := rfl
  target := rfl
  scope := rfl
  shipped := rfl
  errors := rejectionReport d.contract.source d.contract.originals
  witness := h.positive
  rejection := h.negative

theorem branches (h : d.Correspondence) : Cases d.compiler d.inductionPlan where
  load := by
    constructor
    · exact startAlways _ _ _
    all_goals exact (localIff ..).mpr (h.load _)
  inspect := by
    constructor
    · exact startAlways _ _ _
    all_goals exact (localIff ..).mpr (h.inspect _)
  lower := by
    constructor
    · exact startAlways _ _ _
    all_goals exact (localIff ..).mpr (h.lower _)
  emit := by
    constructor
    · exact startAlways _ _ _
    all_goals exact (localIff ..).mpr (h.emit _)
  send := by
    constructor
    · exact startAlways _ _ _
    all_goals exact (localIff ..).mpr (h.send _)
  final := finalImage _
  hot := Journal.replay d.compiler d.service fun a x req => ⟨Extraction.same (h.observed a x req),h.provenance a x req⟩
  cold := h.isolated

theorem conditional (h : d.Correspondence) (deferred : Deferred d.contract.raw d.boundary) :
    CheckedDelivery d.contract.raw d.boundary :=
  includeDeferred rfl (conditionalDelivery (d.ground h) (d.branches h)) deferred

end Development
end Production
