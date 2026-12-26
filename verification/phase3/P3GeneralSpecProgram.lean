import P3GeneralSpecEntry

/- Language-level program judgment. Inputs are selected source units,
   original declaration identities, typed syntax and lexical facts. There
   is no source-text reader, compiler run, generated file or fuel here. -/
namespace Production.Standard.General.Spec.Calculus
open PartC Control Source Contexts Sequence.Fold
open Agreement.Activation
set_option autoImplicit false

-- A task is a static source occurrence, not an assigned answer.
-- Its explicit operands are prior values or declarations. A guarded
-- lookup must agree both before the task and at final scope.
structure Task where
  key : Callee
  path : Catalog.Path
  dependencies : List (Catalog.Guarded Prerequisites.Input)
  lex : Lex
  instances : List Callee
  ty : Ground
  asGuard : Bool
  assertion : Option Site
  tree : Syntax

abbrev Ledger := Prerequisites.Ledger Value

def previous (b : Basis) (l : Ledger) (t : Task) :=
  Prerequisites.operands b.names.project l (l.rank t.key) t.dependencies

def incoming (m : Machine) : Prerequisites.Actual Value → Option Value
  | .header _ => none
  | .answer (.value v) => some v
  | .answer (.guard bit) => some ((m.domain bool).bit bit)

-- A constant slot is read by its actual declaration key. Merely
-- knowing an equally typed value from another dependency cannot
-- substitute for the binding. Headers have no constant value.
def priorKeys (b : Basis) (l : Ledger) (t : Task) :=
  let n := l.rank t.key
  (Catalog.present (Prerequisites.flags l n) t.dependencies).filterMap fun
    | .header _ => none
    | .prior k => some k
    | .named use subst =>
      (Prerequisites.find b.names.project l n use).map fun d => (d.site,subst)

def staticFrame (b : Basis) (l : Ledger) (t : Task) : Lex :=
  {t.lex with constants := fun k => if (priorKeys b l t).contains k then b.constants k else none}

def recorded (b : Basis) (l : Ledger) (tasks : List Task) :=
  ∀ k ty v, b.constants k = some (ty,v) ↔
    k ∈ l.order ∧ l.stored k = .value v ∧
    ∃ t ∈ tasks, t.key = k ∧ t.ty = ty ∧ t.asGuard = false

-- A required initializer may allocate scratch space. Its retained
-- operations and those of each called instance obey the host policy.
-- A fixed result cannot export a pointer into that scratch space.
def staticUse (b : Basis) (trace : Effects.Trace) :=
  let cfg := b.calls.phase
  let graph := Effects.graph b.machine.types cfg.defs cfg.context.observed
  ∀ step ∈ trace, ∀ dep ∈ Effects.dependencies b.machine.types step.2,
    match dep with
    | .uses e => Staging.allowed cfg.config.mode true e = true
    | .invokes k => ∀ e, Staging.Has graph k e → Staging.allowed cfg.config.mode true e = true
    | .through _ => False

def storedResult (b : Basis) (ty : Ground) (v : Value) (h : Heap) :=
  (∃ s, Transfer b.calls.phase.context.types .result ty s ∧ portable true s ∧
    (s = .fixed → v.references = [])) ∧
  Complete b.calls.store [v] ∧
  (∀ p r, Safety.At (Production.Authority.enter h.shared [v]) [v] p r →
    b.calls.store.objects.lookup (Production.origin r) = h.shared.objects.lookup (Production.origin r))

def evaluatedValue (b : Basis) (ops : EntryOps) (l : Ledger) (t : Task)
    (log : List Effect) (v : Value) :=
  let n := l.rank t.key
  Catalog.active (Prerequisites.flags l n) t.path = some true ∧
  ∃ deps, previous b l t = some deps ∧
  let vs := deps.filterMap (incoming b.machine)
  ∃ x h j,
    meaning b t.instances (staticFrame b l t) (singleton (.value (some t.ty) true)) t.tree x ∧
    Control.Runs b.calls.phase.context.project
      (x.eval b.machine (ops.outer t.key))
      (Production.Authority.enter b.calls.store vs) 1 [] (.normal [v]) h j ∧
    staticUse b x.meaning.effects ∧ storedResult b t.ty v h ∧
    log = x.meaning.compileTime

-- A false guard simply deselects an arm. A false #assert cannot be
-- entered as a completed task. FailureOf uses the very same evaluation.
def computed (b : Basis) (ops : EntryOps) (l : Ledger) (t : Task) (log : List Effect) :=
  ∃ v, evaluatedValue b ops l t log v ∧
    (t.assertion.isSome → t.ty = bool ∧ (b.machine.domain bool).read [v]) ∧
    (if t.asGuard then t.ty = bool ∧ l.stored t.key = .guard ((b.machine.domain bool).read [v])
     else l.stored t.key = .value v)

structure Scheduled (b : Basis) (ops : EntryOps) (tasks : List Task) (l : Ledger)
    (logs : Callee → List Effect) : Prop where
  unique : (tasks.map Task.key).Nodup
  once : l.order.Nodup
  values : recorded b l tasks
  selected : b.names.answers = Prerequisites.final l
  belongs : ∀ k ∈ l.order, ∃ t ∈ tasks, t.key = k
  domain : ∀ t ∈ tasks, Catalog.active b.names.answers t.path = some (l.order.contains t.key)
  evaluated : ∀ t ∈ tasks, t.key ∈ l.order → computed b ops l t (logs t.key)

structure Program where
  source : List Procedure
  tasks : List Task
  launch : Launch
  exports : List (String × Callee)
  publicNames : Public
  files : String → Bool
  policies : Attributes.Policies
  references : List Policy.Reference

def active (b : Basis) (p : Program) :=
  p.source.filter fun d => Catalog.active b.names.answers d.path == some true

def enabled (b : Basis) (p : Program) :=
  NameRules.definitions b.names.project b.names.answers b.names.declarations b.names.environment ∧
  (∀ d ∈ p.source, (Catalog.active b.names.answers d.path).isSome) ∧
  (∀ d ∈ active b p, (b.file d.key.1.1).isSome) ∧
  ((active b p).map Procedure.key).Nodup

def preflight (p : Program) := Checks.declarations p.policies p.references

-- A contract covers every actual prefix and the entire successful
-- call, including registered cleanup. An enclosing continuation may
-- settle the debts. A completed process has no later owner to appeal to.
def custody (c : Effects.Model) (data : Contract.Data c) (k : Callee) (s : Contracts.Summary) :=
  ∀ x : Stack.SiteOf, x.declaration = k →
  let sc := Contract.callScope c data x
  ∀ q t u xs ys, Agreement.Activation.Run sc x.id q t u xs ys →
    let f := Agreement.Activation.observe sc x.id q t xs ys
    Custody.rows s f ∧
      (∀ vs, u.2.stack = [] → u.2.current = .finish (.normal vs) →
        vs = [] → Custody.final s f)

def obligations (b : Basis) (data : Contract.Data b.calls.phase.context) (d : Procedure) :=
  let c := b.calls.phase.context
  (d.header.pureFn → Functions.obligations c.program d.key) ∧
  match d.contract with
  | none => True
  | some (api,terms) => ∃ s, Contract.obligations c data d.header api terms s ∧
      custody c data d.key s

-- The table has exactly the live domain, even for unused declarations.
-- A function's retained effects and emitted static observations both
-- come from its own derivation. A runtime visit never repeats that log.
structure Linked (b : Basis) (ops : EntryOps) (p : Program)
    (rows : List (Procedure × Meaning)) (stages : Chain) : Prop where
  selected : enabled b p
  persistent : ∀ d ∈ active b p, ∀ x ∈ d.captured.flatten, x.2.slot.life = .persistent →
    ∀ other ∈ active b p, (ops.outer other.key).any (fun row => row.1 == x.2.slot) →
      (ops.outer d.key).lookup x.2.slot = (ops.outer other.key).lookup x.2.slot
  rowsOf : rows.map Prod.fst = active b p
  bodies : ∀ row ∈ rows, instanceOf b ops row.1 row.2
  keys : ∀ k, (b.calls.phase.context.project.table k).isSome ↔ k ∈ (active b p).map Procedure.key
  heads : ∀ k, (headAt b.calls k).isSome ↔ k ∈ (active b p).map Procedure.key
  policy : ∀ d ∈ active b p, (p.policies.lookup d.key.1).getD {} = d.annotations
  order : lifecycle b.names (active b p) p.launch.kind = some stages
  signatures : ∀ d ∈ active b p, d.key ∈ stages.nullary → entrySignature d
  exported : ∀ x ∈ p.exports, x.2 ∈ (active b p).map Procedure.key
  aliases : (p.exports.map Prod.fst).Nodup
  startup : b.calls.phase.context.project.entry = start p.launch stages p.exports
  representation : b.calls.phase.context.project.encode = id

def mandatory (b : Basis) (p : Program) (data : Contract.Data b.calls.phase.context) :=
  preflight p = .ready ∧ Effects.respectsInputs b.calls.phase.context ∧
    Effects.required b.machine.types b.calls.phase.defs p.files ∧
    ∀ d ∈ active b p, obligations b data d

def staticLog (p : Program) (l : Ledger) (events : Callee → List Effect) (rows : List (Procedure × Meaning)) :=
  l.order.flatMap events ++ p.launch.globalLog ++ rows.flatMap (·.2.compileTime)

-- Runtime observations include normal termination, traps, silent
-- divergence and infinite streams. The only must-observations here
-- are those common to every execution permitted by the source.
def unique (m : Flow.Machine) (input : PartC.Context) (o : Observation) :=
  ∀ q, Flow.enter m input = some q → ∀ other, Flow.Allows m q other → other = o

def behavior (b : Basis) (p : Program) (log : List Effect) : Behavior :=
  let m := b.calls.phase.context.project.machine
  Flow.behavior m p.publicNames (unique m) log

def accepted (b : Basis) (ops : EntryOps) (p : Program) (data : Contract.Data b.calls.phase.context)
    (result : Behavior) :=
  ∃ l events rows stages,
    Scheduled b ops p.tasks l events ∧ Linked b ops p rows stages ∧
    mandatory b p data ∧ result = behavior b p (staticLog p l events rows)

end Production.Standard.General.Spec.Calculus
