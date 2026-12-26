import P3GeneralSpecPorts
import P3GeneralFoldInference

/- Inline callback defaults. The free occurrences below are resolved
   names (including references nested inside a type). Binders, labels
   and the helper's own locals are not free occurrences. -/
namespace Production.Standard.General.Spec.Defaults
open PartC Application Source.Sequence.Fold
set_option autoImplicit false

-- A generic input can be a type parameter or a constant such as an
-- array length. Its identity is its binder, not its spelling at use.
inductive Reference where
  | global (key : Callee)
  | runtime (binder : Site)
  | earlier (binder : Site) (key : String)
  | independent (binder : Site)

structure Literal where
  site : Site
  explicitType : Bool
  inputs : List Reference
  results : List Reference
  body : List Reference

def witness : Reference → Option Site
  | .earlier p _ | .independent p => some p
  | _ => none

def requirements (lit : Literal) : Inline :=
  let used := lit.inputs ++ lit.results ++ lit.body
  ⟨lit.site,used.filterMap witness,lit.inputs.filterMap witness,
    used.filterMap fun | .runtime p => some p | _ => none⟩

def signatureOK (lit : Literal) :=
  (requirements lit).allowed &&
    (lit.explicitType || !lit.inputs.any fun | .independent _ => true | _ => false)

-- Inferred from the input patterns of the literal against its formal
-- callback type. An independent binder must have a unique projected
-- type, including at repeated occurrences. These projections belong
-- to the literal's own signature, never the call-site lexical frame.
structure Hole where
  binder : Site
  paths : List Inference.Origin

def project (n : Native) (port : Signature Ground) (atInput : Inference.Origin) :
    Option Ground := do
  let param ← port.arguments[atInput.index]?
  Inference.projectType (some ∘ n.layout) atInput.path param.type

def inferred (n : Native) (port : Signature Ground) (h : Hole) : Option Ground := do
  let first::rest := h.paths | none
  let t ← project n port first
  guard (rest.all fun path => project n port path == some t)
  return t

-- The enclosing substitution is the selected declaration's own key.
-- A dependency absent from its prefix cannot be invented at the use.
def key (n : Native) (tags : TypeTokens) (parent : Callee)
    (port : Signature Ground) (lit : Literal) (holes : List Hole) : Option Callee := do
  guard (signatureOK lit)
  let earlier := (lit.inputs.filterMap fun
    | .earlier _ name => some name
    | _ => none).eraseDups
  let own := (lit.inputs.filterMap fun
    | .independent p => some p
    | _ => none).eraseDups
  guard (holes.map Hole.binder = own)
  let prior ← earlier.mapM fun name => do
    return (name,← parent.2.lookup name)
  let fresh ← holes.zipIdx.mapM fun (h,i) => do
    return ("$inline/" ++ toString i,tags.token (← inferred n port h))
  guard ((prior ++ fresh).map Prod.fst).Nodup
  return (lit.site,prior ++ fresh)

-- The syntax of the original, selected declaration determines the
-- occurrence and the formal position. All supplied values, including
-- nil and stored callbacks, are covered by the same placed-argument
-- check. A supplied value contributes no helper-body obligation.
inductive Choice where
  | supplied
  | demand (target : Callee)
  deriving DecidableEq

def choose (n : Native) (tags : TypeTokens) (d : Declaration) (direct : Bool)
    (call : Invocation) (binder : Site) (lit : Literal) (holes : List Hole) : Option Choice := do
  let groups ← associate d call
  let some (f,i) := d.original.inputs.zipIdx.find? (fun row => row.1.binder == binder) | none
  guard (!d.staged f && f.param.supplied.isNone && !f.param.variadic)
  let port ← arrow n f.param.type
  -- Resolving the signature and checking the dependencies is mandatory
  -- even on the override path. No helper body is required on that path.
  let instanceKey ← key n tags d.original.key port lit holes
  if (groups.flatMap Group.original).contains i then return .supplied
  guard direct
  return .demand instanceKey

-- A body is required only for the omitted case. Its checked signature
-- and its activation key must be those of the very same specialization.
def satisfies (facts : ParameterUse.Facts) (table : Callee → Option (Linking.Head Ground))
    (port : Signature Ground) : Choice → Prop
  | .supplied => True
  | .demand k => ∃ h, table k = some h ∧ h.key = k ∧ ParameterUse.Fits facts port h

-- "call" is the invocation after variadic projection and before
-- erasing static operands. Projecting does not synthesize an actual
-- for an absent ordinary parameter. Use the real binder position even
-- when an earlier argument supplies multiple values.
def atCall (n : Native) (tags : TypeTokens) (facts : ParameterUse.Facts)
    (table : Callee → Option (Linking.Head Ground)) (d : Declaration)
    (direct : Bool) (call : Invocation) (args : List (List Supply)) (binder : Site)
    (lit : Literal) (holes : List Hole) (result : Choice) :=
  choose n tags d direct call binder lit holes = some result ∧
  ∃ gs placed, ∃ f : Linking.Formal Ground, ∃ i : Nat, ∃ port,
    associate d call = some gs ∧ place (gs.map Group.original) args = some placed ∧
    d.original.inputs[i]? = some f ∧ f.binder = binder ∧
    arrow n f.param.type = some port ∧ satisfies facts table port result ∧
    match result with
    | .supplied => ∃ x e, placed.lookup i = some x ∧ Connect n (.value (some f.param.type)) x e
    | .demand _ => placed.lookup i = none

end Production.Standard.General.Spec.Defaults
