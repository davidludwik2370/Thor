import P3GeneralSpecOutcomes
import P3Station

/- Step B1. The public end point for the compositional rules. Fix the
   source relation and installation independently before asking for this
   proposition. Neither is an existential witness or a proof premise.
   A particular interpreter, intermediate representation, and compiler
   pass boundaries are choices for proving the claim. -/
namespace Production.Standard.Final
open PartC General.Spec
set_option autoImplicit false

-- Data for one interpretation of the selected source. Diagnostics records
-- the source policy's ordered selection of errors, not warnings or notices
-- read from a compiler run. Each selected cause needs its own derivation.
structure Project where
  trees : Production.Syntax.Trees
  basis : Calculus.Basis
  ops : Calculus.EntryOps
  program : Calculus.Program
  data : Contract.Data basis.calls.phase.context
  diagnostics : List Cause

def Project.judges (m : Project) :=
  Calculus.Specification m.basis m.ops m.program m.data

-- A missing import or malformed text may have no abstract program.
-- The concrete reader must define the early faults by source rules.
-- There is deliberately no "unsupported" or "timed out" alternative.
inductive Reading where
  | early (first : Cause) (rest : List Cause)
  | elaborated (m : Project)

abbrev Source := Platform → Input → Origins.Prepared → Reading → Prop

def Original (x : Input) (c : Cause) :=
  Origins.Original x c.location ∧ ∀ site ∈ c.related, Origins.Original x site

def Grounded (p : Platform) (x : Input) (i : Origins.Prepared) : Reading → Prop
  | .early c cs => ∀ d ∈ c::cs, Original x d
  | .elaborated m =>
    m.basis.settings = i.command ∧ Production.Syntax.Project p x m.trees ∧
    (m.trees.map (fun pair => pair.1.key)).Nodup ∧
    (∀ e packet, (e,packet) ∈ m.trees →
      ThorFrontResolve.valid e.raw (ThorFrontResolve.rows packet.input)) ∧
    ∀ c ∈ m.diagnostics, Original x c ∧ m.judges (.stopped (.reject c))

-- None here means *source-level static* divergence. A program that
-- loops at runtime still has a .valid decision with observable behavior.
inductive Result : Reading → Option Decision → Prop where
  | early (c cs) : Result (.early c cs) (some (.invalid c cs))
  | ready {m : Project} {b} :
      m.judges (.ready b) → Result (.elaborated m) (some (.valid b))
  | reject {m : Project} {c cs} :
      m.diagnostics = c::cs → (∀ d ∈ c::cs, m.judges (.stopped (.reject d))) →
      Result (.elaborated m) (some (.invalid c cs))
  | endless {m : Project} :
      m.judges (.stopped .diverge) → Result (.elaborated m) none

-- Independent task order may vary. Keep a log only with the behavior
-- of that very reading. Compare all remaining observations, even if the
-- private machines differ. Incompatible choices remain distinct and
-- must be accounted for by agreement before using a single book.
def paired (expected actual : Behavior) (events : List Effect) :=
  actual.host events ∧ Editing.Equivalent [] expected {actual with host := expected.host}

def possibleLog (src : Source) (p : Platform) (x : Input) (i : Origins.Prepared)
    (expected : Behavior) (events : List Effect) :=
  ∃ r b, src p x i r ∧ Result r (some (.valid b)) ∧ paired expected b events

def collect (src : Source) (p : Platform) (x : Input) (i : Origins.Prepared) :
    Decision → Decision
  | .valid b => .valid {b with host := possibleLog src p x i b}
  | .invalid c cs => .invalid c cs

-- Derive the legacy command interface from source judgments alone.
-- Choosing a representative is safe only with the agreement duty below.
def Settled (src : Source) (env : Scope.Equipment) (p : Platform) (x : Input)
    (answer : Options × Decision) :=
  ∃ i r d, Scope.Entry env p x i ∧ src p x i r ∧
    answer = (i.settings p,collect src p x i d) ∧ Result r (some d)

noncomputable def book (src : Source) (env : Scope.Equipment) : Book := by
  classical
  exact fun p x =>
    if h : ∃ a, Settled src env p x a then some h.choose else none

-- No edit is being applied. The empty rebase compares exactly the public
-- names, callers, host effects, may/must behavior, safety and fault traces
-- without requiring two private representations of memory to be identical.
def Agrees (opts : Options) : Option Decision → Option (Options × Decision) → Prop
  | none, none => True
  | some (.valid b), some (o,.valid other) => o = opts ∧ Editing.Equivalent [] b other
  | some (.invalid c cs), some (o,.invalid d ds) => o = opts ∧ c = d ∧ cs = ds
  | _, _ => False

structure Coverage (src : Source) (env : Scope.Equipment) : Prop where
  read : ∀ p x i, Scope.Entry env p x i → ∃ r, src p x i r
  grounded : ∀ p x i r, Scope.Entry env p x i → src p x i r → Grounded p x i r
  classified : ∀ p x i r, Scope.Entry env p x i → src p x i r → ∃ d, Result r d
  -- A reader cannot hide a mandatory fault by picking an empty report,
  -- even if a different derivation also yields success or divergence.
  faults : ∀ p x i m c, Scope.Entry env p x i → src p x i (.elaborated m) →
    m.judges (.stopped (.reject c)) → ∃ first rest, Result (.elaborated m) (some (.invalid first rest))
  agreement : ∀ p x i r d, Scope.Entry env p x i → src p x i r → Result r d →
    Agrees (i.settings p) (d.map (collect src p x i)) (book src env p x)
  literals : Literal.Rule (book src env) env

-- The tool inventory alone cannot distinguish an installed runtime
-- from a missing one, or adequate service from a zero resource budget.
-- Project only installation facts. In particular no project lookup,
-- compiler result, external choice, cache history or schedule is visible.
structure Resources where
  backend : String
  runtime : Option String
  sdk : Option String
  budget : Nat → Nat

def resources (p : Platform) (tool : String) : Option Resources := do
  let path := fun name => match p.resources (.tool name) with
    | some (.resolved root) => some root
    | _ => none
  let backend ← path "thor/backend-runtime"
  guard (!backend.isEmpty)
  return ⟨backend,path "thor/runtime",path ("odin/root/" ++ tool),p.budget⟩

abbrev Provisioned := Provision.Kit → String → Resources → Prop

def supplied (policy : Provisioned) (p : Platform) (tool : String) :=
  ∃ r, resources p tool = some r ∧ policy (Provision.kit p) tool r

structure Endpoint where
  station : Provision.Process.Station
  provisioned : Provisioned
  baseline : supplied provisioned station.depot.site (Provision.defaultTool station.depot.site)

def Endpoint.tools (e : Endpoint) : Tools :=
  {e.station.tools with equipment := fun p profile =>
    e.station.tools.equipment p profile ∧ supplied e.provisioned p profile.tool}

-- This is the statement to specialize to the reviewed definitions. The
-- proof must provide both fields. Coverage is not a caller assumption.
structure Claim (src : Source) (station : Endpoint) : Prop where
  coverage : Coverage src station.tools.equipment
  commands : Correct (book src station.tools.equipment) station.tools

end Production.Standard.Final
