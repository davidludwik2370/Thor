import P3GeneralFoldSyntax
import P3GeneralConditions

namespace Production.Standard.General.Source.Sequence.Fold
open PartC (Value Site)
open Application
set_option autoImplicit false

-- Type parameters use canonical identities in specialization keys.
-- Their physical spelling is immaterial, equality must reflect identity.
structure TypeTokens where
  token : Ground → Value
  unique : ∀ {a b}, token a = token b → a = b

-- After conversion, one ordered type pack per written expression.
-- Defaults refer to declaration sites, never to written positions.
structure TypeInputs where
  written : List (List Binding)
  defaults : List (Site × Default)

noncomputable def typeAt (prior : List Binding) (written : Option Binding)
    (fallback : Option Default) : Option Ground :=
  match written with
  | some (.plain t) => some t
  | some (.procedure _) => none
  | none => fallback.bind (infer prior)

-- Use original slots until all dependencies have been checked. Only
-- retained slots index the candidate's runtime parameter bindings.
def Instantiates (tags : TypeTokens) (d : Declaration) (call : Invocation)
    (inputs : TypeInputs) (p : Conditions.Proposal) : Prop :=
  d.runtime = p.header ∧ (prepare d call).isSome ∧ (inputs.defaults.map Prod.fst).Nodup ∧
  ∃ (groups : List Group) (slots : List (Nat × Binding)) (bs : List Binding),
    associate d call = some groups ∧
    place (groups.map Group.original) inputs.written = some slots ∧
    bs.length = d.original.inputs.length ∧
    ∀ i f, d.original.inputs[i]? = some f →
      if d.typeInputs.contains f.name then
        ∃ t, typeAt (bs.take i) (slots.lookup i) (inputs.defaults.lookup f.binder) = some t ∧
          bs[i]? = some (.plain t) ∧ nearest p.types f.name = some t ∧
          d.substitution f.name = some (tags.token t)
      else
        ∃ b, bs[i]? = some b ∧ b.type = f.param.type ∧
          (∀ a, slots.lookup i = some a → a = b) ∧
          (d.staged f = false → p.bindings[d.position i]? = some b)

-- Only an omitted type needs its default. The argument pack for a
-- result query has to match the declaration even with no body call.
theorem inferredQuery {prior : List Binding} {j decl args t}
    (found : prior[j]? = some (.procedure decl)) :
    typeAt prior none (some (.resultOf j args)) = some t ↔
      Callable.Query decl args t := by
  simpa [typeAt,infer,found,Callable.Query] using probeIff decl args t

theorem explicitChoice (prior t expr) :
    typeAt prior (some (.plain t)) expr = some t := rfl

theorem inconsistent {prior : List Binding} {i args head}
    (found : prior[i]? = some (.procedure head))
    (different : head.signature.arguments.map Parameter.type ≠ args) :
    typeAt prior none (some (.resultOf i args)) = none := by
  cases eq : typeAt prior none (some (.resultOf i args)) with
  | none => rfl
  | some _ => exact False.elim (different ((inferredQuery found).mp eq).1)

theorem sameType {tags : TypeTokens} {d : Declaration} {name : String} {a b : Ground}
    (first : d.substitution name = some (tags.token a))
    (second : d.substitution name = some (tags.token b)) : a = b :=
  tags.unique (Option.some.inj (first.symm.trans second))

end Production.Standard.General.Source.Sequence.Fold
