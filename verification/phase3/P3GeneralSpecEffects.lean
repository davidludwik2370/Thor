import P3GeneralSpecForms
import P3GeneralFoldResult

/- Effects are a projection of typed operations. Bodies contribute their
   own operations once. Following a call does not inline its body.
   Unreachable alternatives and type queries have no retained operations.
   A possibly reached alternative, post, default or defer contributes its
   operations even if the current sample invocation would skip it. -/
namespace Production.Standard.General.Spec.Effects
open PartC Source Sequence Fold Application
set_option autoImplicit false

-- An inductive judgment follows only by-value fields. Use the whole
-- substitution as the lookup key. A forward pointer to the enclosing
-- record is fine, a cycle consisting solely of by-value fields is not.
-- Promotion at a fn return or publication may have to copy the backing.
inductive Plain (n : Native) (promote : Bool) : Ground → Prop where
  | atom {x} : Numbers.Kind.read x = none → (promote → x ≠ "string") →
      Plain n promote (.native x)
  | indirect {a t} : Plain n promote (.pointer a t)
  | procedure {f cc ps ts} : Plain n promote (.callable f cc ps ts)
  | header {t} : promote = false →
      ((∃ e, t = .slice e ∨ t = .dynamic e ∨ t = .set e) ∨
        (∃ k v, t = .map k v) ∨ (∃ fs, t = .aggregate "soa[]" fs)) →
      Plain n promote t
  | named {k} : Plain n promote (n.layout k) → Plain n promote (.declared k)
  | inlineArray {len t} : Plain n promote t → Plain n promote (.fixed len t)
  | record {tag fs} : tag ∈ ["struct","pair","union","fixed-capacity","soa.row"] →
      (∀ f ∈ fs, Plain n promote f.2) → Plain n promote (.aggregate tag fs)

-- Ordered local obligations. A target is the resolved instance, never
-- the spelling of an alias. A callback with several possible targets
-- contributes all their edges. An unproved target set is opaque.
inductive Step where
  | primitive (op : Primitive)
  | invoke (key : Callee)
  | opaque
  | copy (ty : Ground) (promote : Bool)
  | allocate
  | dispose
  | escapingWrite
  | fatal

abbrev Trace := List (Site × Step)
def dispatch (p : Site) : Option (List Callee) → Trace
  | none => [(p,.opaque)]
  | some ks => ks.map fun k => (p,.invoke k)

-- This exception belongs to the reporter itself. Earlier operations,
-- a wrapped optional producer, and eager caller operands stay outside.
inductive Report where
  | panic | failureHandler | assertion | ensure | optional

def reporting (p : Site) (_ : Report) (eager : Trace) : Trace :=
  eager ++ [(p,.fatal)]

def interface (h : Callable.Header) : Trace :=
  (h.inputs.map fun x => (x.binder,.copy x.param.type false)) ++
  (h.outputs.map fun y => ((y.binder.map Prod.snd).getD h.key.1,.copy y.type h.pureFn))

noncomputable def cost (n : Native) : Step → Policy.Action := by
  classical
  exact fun
    | .primitive (.core op) => Resolved.Core.Allocation.classify op
    | .primitive .mutableGlobal | .escapingWrite => .nonAllocating
    | .primitive .uncheckedForeign | .primitive .randomness | .opaque => .unresolved
    | .invoke k => .target k
    | .copy t promote => if Plain n promote t then .nonAllocating else .mayAllocate
    | .allocate => .allocate
    | .dispose => .mayAllocate
    | .fatal => .reporting

-- A no_alloc exception cannot make an arbitrary foreign call, a mutable
-- global or an escaping write admissible at compile time.
noncomputable def dependencies (n : Native) (x : Step) : List Dependency :=
  let extra := match x with
    | .primitive op => primitiveUse op
    | .escapingWrite => [.uses .escapingWrite]
    | .opaque => [.uses .unknownTarget]
    | _ => []
  extra ++ match cost n x with
    | .target k => [.invokes k]
    | .allocate | .mayAllocate | .unresolved => [.uses .allocation]
    | _ => []

-- The table is indexed by the active declarations, including runtime
-- initializers and declarations with no callers. A missing body cannot
-- satisfy a reached promise, even if it has a visible annotation.
structure Body where
  head : Callable.Header
  retained : Trace
  policy : Attributes.Policy

abbrev Table := Callee → Option Body

def steps (defs : Table) (k : Callee) : Trace :=
  match defs k with
  | some b => interface b.head ++ b.retained
  | none => [(k.1,.opaque)]

noncomputable def charges (n : Native) (defs : Table) : Policy.Effects :=
  fun k => (steps defs k).map fun (p,x) => ⟨p,cost n x⟩

def required (n : Native) (defs : Table) (filePolicy : String → Bool) :=
  ∀ k b, defs k = some b → b.head.key = k ∧
    (b.policy.free.isSome ∨ filePolicy k.1.1 → Policy.noAllocation (charges n defs) k)

-- Retain the independent effects of all admissible prefixes (including
-- indirect dispatch and attempted writes). Add implicit storage at the
-- typed boundaries, even when no actual invocation has a positive size.
def graph (n : Native) (defs : Table) (observed : Staging.Graph) : Staging.Graph where
  direct k e := observed.direct k e ∨ ∃ pair ∈ steps defs k, .uses e ∈ dependencies n pair.2
  calls k j := observed.calls k j ∨ ∃ pair ∈ steps defs k, .invokes j ∈ dependencies n pair.2

-- The earlier reader has a finite resolved-tree vocabulary. Use its
-- machine at this boundary, without requiring the abstract derivation
-- to pass through that reader. All clients share this very same table.
structure Model where
  project : Control.Project Value
  layout : Incoming.Layout
  clauses : Callee → Incoming.Clauses
  truth : List Value → Bool
  tags : TypeTokens
  program : Functions.Program
  host : String × String

def Model.types (c : Model) := c.layout.types
def Model.root (c : Model) (q : Flow.Config c.project.machine) :=
  (∃ k, Admits c.program k q) ∨ ∃ i, Flow.enter c.project.machine i = some q

def Model.dispatch (c : Model) (k j : Callee) :=
  ∃ entry, c.root entry ∧ ∃ h vs fs n log rest site, Active c.project entry
    (Control.config c.project h (.action (.indirect site j.1 (.call j site vs))) fs n)
    log (k :: rest)

def Model.observed (c : Model) : Staging.Graph where
  direct k e := ∃ b, c.program.body k = some b ∧ possible b e
  calls := c.dispatch

-- Bind the use graph even for a body that violates its permission.
-- Discharge this separate obligation only on the successful route.
def readOnlyConflict (c : Model) (k : Callee) (binder : Site) (includeUnknown : Bool) :=
  let uses := c.program.permissions.uses
  let checked := if includeUnknown then uses else {uses with unknown := fun _ => False}
  ∃ h, c.program.head k = some h ∧ ∃ f ∈ h.inputs,
    f.binder = binder ∧ f.param.permission = .readOnly ∧
      ∃ route, Lifetime.NeedsWrite checked ⟨k,binder,route⟩

def respectsInputs (c : Model) := ∀ k binder, ¬readOnlyConflict c k binder true

-- No independent function machine and no hand-picked input domain.
-- Resolved signatures, caller obligations and host calls refer to the
-- same declarations as the retained operations.
structure Linked (n : Native) (defs : Table) (c : Model) : Prop where
  headers : ∀ k, (defs k).map Body.head = c.program.head k
  types : ∀ k t, c.types k = some t → n.layout k = t
  declared : ∀ k, (c.program.body k).isSome → (c.program.head k).isSome
  bodies : ∀ k h, c.program.head k = some h →
    ∃ b, c.program.body k = some b ∧ b.machine = c.project.machine ∧
      ∀ q, b.inputs q ↔ Incoming.Entry c.layout (c.clauses k) c.project c.program h b q
  direct : ∀ k e, c.program.effects k e ↔ (graph n defs c.observed).direct k e
  indirect : ∀ k j, c.dispatch k j →
    ∃ pair ∈ steps defs k, pair.2 = .invoke j ∨ pair.2 = .opaque
  closed : ∀ k j, (graph n defs c.observed).calls k j → (c.program.head j).isSome
  edges : ∀ k j, (Functions.graph c.program).calls k j ↔ (graph n defs c.observed).calls k j

end Production.Standard.General.Spec.Effects
