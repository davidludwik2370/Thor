import P3FinalDiagnostics

/- Bind the mutually recursive table without executing it or requiring a
   topological order on procedures. The roots include unused monomorphic
   definitions. Only written occurrences can introduce specializations. -/
namespace Production.Standard.Final.Link
open PartC (Callee Site)
open General General.Spec General.Source General.Spec.Calculus Source.Sequence.Fold
open Scopes Contexts
set_option autoImplicit false

def mentions (b : Basis) (k : Callee) (f : Form) :=
  f = .application (.reference k) ∨
    ∃ a h, Written.callForm f = some a ∧ Selection.selects a.selection h ∧
      (h.key = k ∨ ∃ slot ∈ b.calls.inlineAt h.key,
        (a.selection.group.declaration h.key).defaults.lookup slot.binder =
          some (b.calls.addressOf k))

inductive Needs (b : Basis) (k : Callee) : Calculus.Syntax → Prop where
  | here {tag : Forms.Tag Form} {p gs xs} : mentions b k tag.syntaxData →
      Needs b k (.node tag p gs xs)
  | child {tag p gs xs t} : t ∈ xs → Needs b k t → Needs b k (.node tag p gs xs)

-- A self-reference, or a mutually recursive group without an outside
-- use, cannot introduce a new generic instance by circular reasoning.
inductive Required (s : Raw.Universe) (m : Final.Project) (gs : List Storage.Group) :
    Callee → Prop where
  | declared {d v sig} : d ∈ m.program.source → atSource s m v → v.enters d →
      Raw.child v.node "type" = some sig → ¬Raw.Types.hasPoly sig →
      d.key.2 = v.sub → (∀ parent ∈ d.enclosing, Required s m gs parent) →
      Required s m gs d.key
  | call {d k} : d ∈ m.program.source → Required s m gs d.key →
      Needs m.basis k d.tree → Required s m gs k
  | job {t k} : t ∈ m.program.tasks → (∀ owner ∈ t.instances, Required s m gs owner) →
      Needs m.basis k t.tree → Required s m gs k
  | initializer {g t k} : g ∈ gs → t ∈ g.trees → Needs m.basis k t → Required s m gs k

-- ApplicationAt checks the expected callback interface and every
-- possible saved address at the call itself. The transitive graph only
-- records the resulting instance pairs. In particular it cannot invent
-- a different formal slot or a mismatched signature for an existing pair.
def edges (env : Phases.Environment) (e : Functions.Edge) :=
  (Effects.graph env.native env.defs env.context.observed).calls e.caller e.selected ∧
    e.slot = none ∧ ∃ h, env.context.program.head e.selected = some h ∧ e.expected = h.signature

def symbols (m : Final.Project) :=
  let b := m.basis
  let c := b.calls.phase.context
  (∀ k h, c.program.head k = some h ↔ ∃ d ∈ m.program.source, d.key = k ∧ d.header = h) ∧
    (∀ d ∈ m.program.source, c.clauses d.key = d.contract) ∧
    (∀ e, c.program.edges e ↔ edges b.calls.phase e) ∧
    c.project.encode = id ∧
    ∀ k, (c.project.table k).isSome ↔ (c.program.head k).isSome

-- A failed job or declaration need not have a completed runtime program.
-- Every body used to interpret a prefix still has to be the meaning of
-- the corresponding written tree. Do not use a failure to find a link
-- or to finish a ledger as a diagnostic.
def installed (m : Final.Project) (d : Procedure) :=
  let b := m.basis
  (∃ r, instanceOf b m.ops d r) ∨
  (∃ why, sourceFault b (expected []) d.tree why) ∨
  ¬(d.frame b.machine |>.map Prod.fst).Nodup ∨
  ∃ x, d.header.outputs ≠ [] ∧
    Calculus.meaning b (d.key::d.enclosing)
      {head := d.header, locals := d.frame b.machine :: d.captured,
       tail := d.header.pureFn, constants := b.constants} (expected []) d.tree x ∧
    x.meaning.stops = false

structure Bound (s : Raw.Universe) (m : Final.Project) (gs : List Storage.Group) : Prop where
  scope : enabled m.basis m.program
  selected : active m.basis m.program = m.program.source
  needed : ∀ d ∈ m.program.source, Required s m gs d.key
  signatures : symbols m
  derived : ∀ d ∈ m.program.source, installed m d

end Production.Standard.Final.Link
