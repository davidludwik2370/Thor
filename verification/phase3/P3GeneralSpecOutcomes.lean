import P3GeneralSpecProgram

namespace Production.Standard.General.Spec.Calculus
open PartC Control Source Contexts Sequence.Fold
set_option autoImplicit false

-- A position in an active tree. Propagate exactly the demand used
-- for successful interpretation. A preceding unresolved constraint
-- blocks dependent diagnoses. It is never evidence against this child.
inductive Within (b : Basis) : Expected → Syntax → Expected → Forms.Tag Form →
    Port → List Grouping → List Syntax → Prop where
  | root {w t p gs xs} : Within b w (.node t p gs xs) w t p gs xs
  | child {w t p gs} {xs : List Syntax} {uses : List Expected} {j : Nat}
      {innerCtx node port sub operands} {arg : Syntax} {u : Expected} :
      partition b.machine.types w gs (xs.map Contexts.port) = some uses →
      xs[j]? = some arg → uses[j]? = some u →
      Within b u arg innerCtx node port sub operands →
      Within b w (.node t p gs xs) innerCtx node port sub operands

inductive FailureKind where
  | reject (cause : Production.Cause)
  | diverge

def demandError (o : Occurrence) (name : String) : FailureKind :=
  .reject ⟨"check",name,o.atSource,[]⟩

def application : Form → Option Phases.Call
  | .application (.call a) | .surface (.service _ a) => some a
  | _ => none

-- A negative judgment needs a specific violated premise. In particular
-- an absent host answer is divergence only for a job selected to run.
-- Neither failure to find a derivation nor a missing native fact is a
-- diagnostic. The input of this judgment is an abstract typed source,
-- so it diagnoses a bad connection independently of any proposed cast.
inductive Conflict (b : Basis) (w : Expected) (t : Forms.Tag Form) (p : Port)
    (gs : List Grouping) (xs : List Syntax) : FailureKind → Prop where
  | connection :
      (∀ es, ¬Pack b.machine.types (w.positions.map Demand.need) p.raw es) →
      Conflict b w t p gs xs (demandError t.atUse "type-or-arity")
  | groups : partition b.machine.types w gs (xs.map Contexts.port) = none →
      Conflict b w t p gs xs (demandError t.atUse "operand-context")
  | skip {sub partialEnum rows} :
      t.syntaxData = .branch (.switchOn sub partialEnum rows) →
      (∃ r ∈ rows, r.ending = .keep) → w.use ≠ .wholeAssignment →
      Conflict b w t p gs xs (demandError t.atUse "switch-skip")
  | overload {a} :
      t.syntaxData = .application (.query a) ∨ application t.syntaxData = some a →
      a.atUse = t.atUse.atSource → Selection.rejects a.selection →
      Conflict b w t p gs xs (demandError t.atUse "fn-specialize")
  | rejected {a why} :
      application t.syntaxData = some a → a.atUse = t.atUse.atSource →
      Phases.decision b.calls.phase a (b.calls.choices t.atUse) (.reject why) →
      Conflict b w t p gs xs (.reject why)
  | diverged {a} :
      application t.syntaxData = some a → a.atUse = t.atUse.atSource →
      Phases.decision b.calls.phase a (b.calls.choices t.atUse) .diverge →
      Conflict b w t p gs xs .diverge

def sourceFault (b : Basis) (root : Expected) (tree : Syntax) (failure : FailureKind) :=
  ∃ w t p groups xs, Within b root tree w t p groups xs ∧ Conflict b w t p groups xs failure

def prefixAt (b : Basis) (ops : EntryOps) (p : Program) (t : Task) (l : Ledger) :=
  l.order.Nodup ∧ t.key ∉ l.order ∧
    b.names.answers = Prerequisites.final l ∧ recorded b l p.tasks ∧
    Catalog.active (Prerequisites.final l) t.path = some true ∧
    (previous b l t).isSome ∧
    ∀ k ∈ l.order, ∃ task ∈ p.tasks, task.key = k ∧ ∃ log, computed b ops l task log

def earlier (b : Basis) (ops : EntryOps) (p : Program) (t : Task) :=
  ∃ l, prefixAt b ops p t l

inductive FailureOf (b : Basis) (ops : EntryOps) (p : Program)
    (data : Contract.Data b.calls.phase.context) : FailureKind → Prop where
  | task {t problem} :
      t ∈ p.tasks → earlier b ops p t →
      sourceFault b (singleton (.value (some t.ty) true)) t.tree problem →
      FailureOf b ops p data problem
  | assertion {l t site log v} :
      t ∈ p.tasks → prefixAt b ops p t l → t.assertion = some site → t.ty = bool →
      evaluatedValue b ops l t log v → (b.machine.domain bool).read [v] = false →
      FailureOf b ops p data (.reject ⟨"check","program-odin",site,[]⟩)
  | staticEffect {l t x} :
      t ∈ p.tasks → prefixAt b ops p t l →
      meaning b t.instances (staticFrame b l t) (singleton (.value (some t.ty) true)) t.tree x →
      ¬staticUse b x.meaning.effects →
      FailureOf b ops p data (.reject ⟨"check","phase-run",t.key.1,[]⟩)
  | declarations {l events c cs} :
      Scheduled b ops p.tasks l events → preflight p = .invalid c cs →
      FailureOf b ops p data (.reject c)
  | restricted {k site} :
      -- An unsupported use prevents admission, but alone proves no write.
      Effects.readOnlyConflict b.calls.phase.context k site false →
      FailureOf b ops p data (.reject ⟨"check","binding-slice",site,[]⟩)
  | signature {l events d} :
      Scheduled b ops p.tasks l events → d ∈ active b p →
      (p.launch.kind = .process d.key ∨ d.hook ≠ .ordinary) → ¬entrySignature d →
      FailureOf b ops p data (.reject ⟨"check","call-site",d.key.1,[]⟩)
  | procedure {l events d problem} :
      Scheduled b ops p.tasks l events → d ∈ active b p →
      sourceFault b (expected []) d.tree problem →
      FailureOf b ops p data problem
  | collision {l events d} :
      Scheduled b ops p.tasks l events → d ∈ active b p → ¬(d.frame b.machine |>.map Prod.fst).Nodup →
      FailureOf b ops p data (.reject ⟨"check","names-scope",d.key.1,[]⟩)
  | fallthrough {l events d x} :
      Scheduled b ops p.tasks l events → d ∈ active b p → d.header.outputs ≠ [] →
      meaning b (d.key::d.enclosing)
        {head := d.header, locals := d.frame b.machine :: d.captured, tail := d.header.pureFn,
         constants := b.constants}
        (expected []) d.tree x → x.meaning.stops = false →
      FailureOf b ops p data (.reject ⟨"check","eval-exit",d.key.1,[]⟩)
  | forbidden {l events rows stages d path} :
      Scheduled b ops p.tasks l events → Linked b ops p rows stages → d ∈ active b p →
      (d.annotations.free.isSome ∨ p.files d.key.1.1) →
      Policy.Charge (Effects.charges b.machine.types b.calls.phase.defs) d.key path →
      FailureOf b ops p data (.reject ⟨"check","attr-no-alloc",d.key.1,[]⟩)
  | function {l events rows stages d} :
      Scheduled b ops p.tasks l events → Linked b ops p rows stages → d ∈ active b p →
      d.header.pureFn → ¬Functions.obligations b.calls.phase.context.program d.key →
      FailureOf b ops p data (.reject ⟨"check","fn-input",d.key.1,[]⟩)
  | contract {l events rows stages d api terms} :
      Scheduled b ops p.tasks l events → Linked b ops p rows stages → d ∈ active b p →
      d.contract = some (api,terms) →
      (∀ s, ¬(Contract.obligations b.calls.phase.context data d.header api terms s ∧
        custody b.calls.phase.context data d.key s)) →
      FailureOf b ops p data (.reject ⟨"check","contract-check",d.key.1,[]⟩)

-- This is a relation, not an algorithm with a catch-all rejection.
-- Its successful branch retains the process behavior, including
-- nondeterminism and nontermination. An interrupted analysis supplies
-- no judgment. Failure causes here are source obligations, not CLI text.
inductive Outcome where
  | ready (semantics : Behavior)
  | stopped (why : FailureKind)

inductive Specification (b : Basis) (ops : EntryOps) (p : Program)
    (data : Contract.Data b.calls.phase.context) : Outcome → Prop where
  | ready {r} : accepted b ops p data r → Specification b ops p data (.ready r)
  | stopped {f} : FailureOf b ops p data f → Specification b ops p data (.stopped f)

end Production.Standard.General.Spec.Calculus
