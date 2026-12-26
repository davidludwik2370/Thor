import P3FinalSchedule

/- Native facts are indexed by the selected tool, target and type layout.
   A byte decoder, one strict operation or a storage representation has
   no access to an unevaluated Thor term, its caller or its verdict. -/
namespace Production.Standard.Final.Values
open PartC (Site Callee Value)
open General General.Source General.Spec General.Spec.Calculus Source.Sequence.Fold
open Scopes
set_option autoImplicit false

structure ABI where
  atom : Written.LexicalAtom
  conversions : Signatures.Conversions
  machine : Machine
  layout : Incoming.Layout
  tags : TypeTokens
  scalars : Scalars
  containers : Containers
  text : Text
  tests : Tests
  strict : String → List Supply → Option Calculus.Primitive
  -- A comprehension's native storage depends on the input, requested
  -- columns and destination, never the loop body or filter results.
  buffer : Ground → Nat → List Ground → Ground → Bool → Option Builder
  field : Names.Using.Step → Ground → Option Ground
  project : Names.Using.Step → Value → Code
  location : Site → Value
  locationType : Ground
  split : List Ground → Value → List Value
  callback : Value → Option Callee
  service : Origin.Native → Callee → Option Service
  sort : Origin.Native → Callee → Option Sorted.Installed
  sorter : Sorted.NativeSort Value
  form : Callee → Option Wiring.Form

-- A nominal type keeps its identity at uses. Its storage description
-- must expose the declared fields, never refer directly back to itself.
def shapeAt (rows bases : Layouts) (k : Callee) : Option Ground := do
  if let some ty := rows k then return ty
  let ty ← bases k
  if let .declared key := ty then
    if let some row := rows key then return row
    guard (key != k)
  return ty

def declared (s : Raw.Universe) (a : Catalog.Answers) : Layouts :=
  shapeAt (Raw.Check.Written.layouts s a)
    (Raw.Types.baseTypes s a (Raw.Types.definitions s a) (Raw.constants s a a))

-- Only the source stamp fixes panic text and the current procedure.
-- A native switch table cannot supply the name of a different caller.
def installed (abi : ABI) (env : Origin.Environment) : Installed :=
  ⟨abi.form,⟨env,abi.service⟩,⟨env,abi.sort⟩,abi.sorter⟩

structure Fixed (abi : ABI) (s : Raw.Universe) (m : Final.Project) : Prop where
  machine : m.basis.machine = abi.machine
  layout : m.basis.calls.phase.context.layout = abi.layout
  types : ∀ k t, declared s m.basis.names.answers k = some t →
    abi.layout.types k = some t
  tags : m.basis.calls.phase.context.tags = abi.tags
  scalar : m.basis.scalars = abi.scalars
  index : m.basis.containers = abi.containers
  format : m.basis.text = abi.text
  native : m.basis.odin = abi.strict
  libraries : m.basis.installed = installed abi m.basis.names.environment
  field : m.basis.names.select = abi.field
  columns : ∀ ty step column offset,
    Raw.Types.stepAt (Raw.Types.definitions s m.basis.names.answers) ty step = some (column,offset) →
    abi.field step ty = some column.type
  projection : m.basis.names.projectField = abi.project
  stamp : m.basis.names.location = abi.location
  locationType : m.basis.names.locationType = abi.locationType
  decode : m.basis.calls.decode = abi.callback
  split : m.basis.calls.split = abi.split
  tests : m.basis.tests = {abi.tests with
    text := m.basis.tests.text, name := m.basis.tests.name}
  original : ∀ v, atSource s m v →
    Raw.spelling v.unit v.node = some (m.basis.tests.text v.key)
  names : ∀ v, atSource s m v → ∀ d ∈ m.program.source, v.enters d →
    m.basis.tests.name d.key = v.decl.binder.entry.name

def bufferAt (abi : ABI) (s : Raw.Universe) (m : Final.Project) : Written.Boundary :=
  fun v tag _ _ =>
    match tag.syntaxData with
    | .collection (.gather dst bs spread _) =>
      ∃ literal b, Raw.Collection.read v.node = some literal ∧
        (∀ t, literal.kind = some t → Written.typeAt s m.basis.names.answers v t = some dst) ∧
        m.basis.builders tag.atUse = some b ∧
        abi.buffer b.input.source bs.length b.produced dst spread = some b
    | _ => True

end Production.Standard.Final.Values
