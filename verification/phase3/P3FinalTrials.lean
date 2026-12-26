import P3FinalHeaders

/- Bind the premises of Selection, not its result. Each possible
   substitution gets its own placement and native conversion costs.
   No list of emitted function bodies is used as the candidate set. -/
namespace Production.Standard.Final.Signatures
open PartC (Callee Site Value)
open General General.Spec General.Source General.Spec.Calculus
open Source.Sequence.Fold Scopes Written
set_option autoImplicit false

-- Native facts are local to one value or conversion. In particular the
-- external operations cannot see the group, its rank or its competitors.
structure Conversions where
  literal : Spec.Literal → Option Value
  extent : Nat → Value
  convert : Supply → Option Value → Bool → Ranking.NativeCheck
  fallback : Ground → Option Value → Nat
  variadic : Ground → Variadic.Pack
  features : List String → Nat

def occurrence : Calculus.Syntax → Occurrence
  | .node tag .. => tag.atUse

def original (op : Conversions) (m : Project) (x : Calculus.Syntax) (i : Nat) (a : Supply) (obs : Option Value) :=
  match a with
  | .typed ty .typeArg => obs = some (m.basis.calls.phase.context.tags.token ty)
  | .typed _ .constant => obs = m.basis.calls.known (occurrence x) i ∧ obs.isSome
  | .untyped x => obs = op.literal x
  | _ => obs = none

def arguments (op : Conversions) (m : Project) (src : Invocation) (xs : List Calculus.Syntax) :=
  src.args.length = xs.length ∧ ∀ z ∈ xs.zip src.args,
    let raw := (Contexts.port z.1).raw
    z.2.values.length = raw.length ∧
    ∀ j a val, raw[j]? = some a → z.2.values[j]? = some val → original op m z.1 j a val

def anyInt (h : SignatureText) (label : Option String) (pos : Nat) : Bool := Id.run do
  let i := match label with
    | some n => (h.ins.map SlotText.name).idxOf n
    | none => min pos ((h.ins.findIdx? SlotText.rest).getD pos)
  let some f := h.ins[i]? | return false
  return integerPort h.decl.unit f.pos

def conversions (op : Conversions) (h : SignatureText) (src : Invocation)
    (xs : List Calculus.Syntax) :=
  (xs.zip src.args).zipIdx.map fun ((x,z),i) =>
    let offset := ((src.args.take i).map (fun (b : Argument) => b.values.length)).sum
    ((Contexts.port x).raw.zip z.values).zipIdx.map fun ((a,v),j) =>
      op.convert a v (anyInt h z.label (offset+j))

def competing (s : Raw.Universe) (m : Project) (h : SignatureText) (key : Site) :=
  atSource s m h.decl ∧ read h.decl = some h ∧ h.decl.binder = key

def rankInputs (op : Conversions) (h : SignatureText) (xs : List Calculus.Syntax)
    (g : Ranking.Group) (k : Callee) :=
  let d := g.declaration k
  let scheme := g.scheme k
  let args := d.original.inputs
  let grades := (g.native k).grades
  let features := (Raw.details h.sig).attributes.filterMap fun (n,v) =>
    if n != "target_feature" then none else some v
  scheme.implicitTypes = patterns h ∧
    scheme.valueDimensions = !(dimensions h).isEmpty ∧
    scheme.rest = h.ins.findIdx? SlotText.rest ∧
    scheme.defaults = args.filterMap (fun f =>
      if (d.defaults.lookup f.binder).isSome then some (f.binder,f.param.type) else none) ∧
    g.conversions k = conversions op h g.syntaxAtCall xs ∧
    (g.native k).features = op.features features ∧
    (∀ i : Nat, ∀ f : Linking.Formal Ground, ∀ score, args[i]? = some f → grades[i]? = some (Ranking.Grade.fallback score) →
      score = op.fallback f.param.type (d.defaults.lookup f.binder)) ∧
    (∀ j, ∀ f : Linking.Formal Ground, scheme.rest = some j → args[j]? = some f → g.pack k = op.variadic f.param.type)

def evidenceAt (m : Project) (t : Ground) (b : Application.Binding) :=
  b.type = t ∧ match b with
  | .plain _ => (arrow m.basis.machine.types t).isNone
  | .procedure decl => headAt m.basis.calls decl.key = some decl

-- The callable interface of a written argument can retain its result
-- labels. An arbitrary substitute with the same erased arrow cannot
-- provide the names of the dependent result.
def operandsAt (m : Project) (d : Declaration) (v : Variadic.View)
    (typing : TypeInputs) (scope : Raw.Types.Prefix) :=
  ∃ groups slots, associate d v.call = some groups ∧
    Application.place (groups.map Group.original) typing.written = some slots ∧
    (∀ i arg, slots.lookup i = some arg →
      ∃ f, d.original.inputs[i]? = some f ∧
        if d.typeInputs.contains f.name then arg = .plain arg.type ∧
          d.substitution f.name = some (m.basis.calls.phase.context.tags.token arg.type)
        else evidenceAt m f.param.type arg ∧
          (∀ h, arg = .procedure h → ∃ p, scope.findName f.name = some p ∧
            (p.meaning = .value f.param.type ∨
             ∃ cb, p.meaning = .target cb ∧ h.outputs = cb.head.outputs))) ∧
    ∀ f ∈ d.original.inputs, d.typeInputs.contains f.name →
      (match d.defaults.lookup f.binder with
       | some value => ∃ t, value = m.basis.calls.phase.context.tags.token t ∧
           typing.defaults.lookup f.binder = some (.literal t)
       | none => typing.defaults.lookup f.binder = none)

-- Reconstruct outer type scopes from the enclosing instance keys.
-- Both directions of the overload comparison use those same frames.
def outerTypes (m : Project) (parents : List Callee) (frames : Lexical Ground) :=
  parents.length = frames.length ∧ ∀ z ∈ parents.zip frames,
    let names := z.1.2.filterMap fun pair =>
      if pair.1.startsWith "$" then some (pair.1.drop 1).toString else none
    z.2.map Prod.fst = names ∧ ∀ p ∈ z.2,
      z.1.2.lookup ("$" ++ p.1) = some (m.basis.calls.phase.context.tags.token p.2)

def row (s : Raw.Universe) (m : Project) (op : Conversions)
    (xs : List Calculus.Syntax) (a : Selection.Input) (p : Application.Conditions.Proposal) :=
  let k := p.header.key
  let d := a.group.declaration k
  ∃ h v gs scope, competing s m h k.1 ∧
    Ranking.candidate a.group k = some v ∧ associate d v.call = some gs ∧
    typed s m h d p.types (gs.flatMap Group.original) scope ∧
    outerTypes m h.decl.owners (a.surrounding k.1) ∧
    d.externalOrEntry = (m.program.launch.kind.keys.contains k || m.program.exports.any (·.2 == k)) ∧
    a.order k.1 = order h ∧ a.dimensions k.1 = dimensions h ∧
    rankInputs op h xs a.group k ∧ operandsAt m d v (a.typing k) scope ∧
    a.clauses k.1 = h.clauses.map (Selection.Clause.nativeBool ∘ Raw.site h.decl.unit) ∧
    (∀ t ∈ h.clauses,
      a.constants.boolean ⟨p.types,p.bindings,k⟩ (Raw.site h.decl.unit t) =
        (((interpreted (reader s m h) scope t).bind Raw.Types.Part.scalar).bind
          Raw.Constant.flag?).map Application.Conditions.Where.OperandMode.constantBool)

def input (m : Project) (op : Conversions) (a : Selection.Input) :=
  a.tags = m.basis.calls.phase.context.tags ∧ a.layouts = m.basis.calls.phase.context.types ∧
  a.extent = op.extent

-- Bidirectional. The reverse implication quantifies over every
-- source-supported rival, including one missing from the current table.
-- A row cannot be suppressed by leaving its conversion entries empty.
def trials (s : Raw.Universe) (m : Project) (op : Conversions)
    (xs : List Calculus.Syntax) (a : Selection.Input) :=
  input m op a ∧ arguments op m a.group.syntaxAtCall xs ∧
  ∀ member ∈ Selection.alternatives a.target, ∀ p,
    (Selection.applicable a member p → row s m op xs a p) ∧
    (∀ other : Selection.Input, input m op other → other.target = a.target →
      other.group.syntaxAtCall = a.group.syntaxAtCall → other.group.spread = a.group.spread →
      Selection.applicable other member p → row s m op xs other p →
      Selection.applicable a member p)

end Production.Standard.Final.Signatures
