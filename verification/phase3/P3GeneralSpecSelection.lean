import P3GeneralSpecContexts
import P3GeneralWhere
import P3GeneralFoldRanks
import P3GeneralCandidates

/- A call is one problem over all the visible declarations. No selected
   header, candidate list, per-member verdict or rank is an input. -/
namespace Production.Standard.General.Spec.Selection
open PartC Source Source.Sequence.Fold Application
set_option autoImplicit false

-- The leaves are constant subexpressions at their *defining* sites,
-- elaborated under this instance. The inherited ordered comparison
-- uses their common type, including when the values are not integers.
inductive Clause where
  | nativeBool (operand : Site)
  | types (neg : Bool) (needle : Site) (items : List Site)
  | values (neg : Bool) (needle : Site) (items : List Site)
  | interval (neg closed : Bool) (needle lo hi : Site)
  | negate (arg : Clause)
  | both (left right : Clause)
  | either (left right : Clause)

structure ConstantsAt where
  boolean : Conditions.Env → Site → Option Conditions.Where.OperandMode
  typeAt : Conditions.Env → Site → Option Ground
  dataAt : Conditions.Env → Site → Option (Ground × Value)
  comparisons : Ground → Choice.Domain Value

-- none means missing elaboration, never a reason to discard a rival.
-- The operands are checked constants, after contextual coercion.
def holds (c : ConstantsAt) (e : Conditions.Env) : Clause → Option Bool
  | .nativeBool loc => do
      match ← c.boolean e loc with
      | .constantBool b => some b
      | .other => some false
  | .types neg x xs => Collection.constraint neg (c.typeAt e x) (xs.map (c.typeAt e))
  | .values neg x xs => do
      let (t,a) ← c.dataAt e x
      let items ← xs.mapM (c.dataAt e)
      guard (items.all (·.1 == t))
      return (items.any fun v => (c.comparisons t).test .eq a v.2) != neg
  | .interval neg closed x low high => do
      let (t,a) ← c.dataAt e x
      let (u,b) ← c.dataAt e low
      let (v,d) ← c.dataAt e high
      guard (t == u && t == v)
      return Choice.between (c.comparisons t) closed a b d != neg
  | .negate a => (!·) <$> holds c e a
  | .both a b => do if ← holds c e a then holds c e b else pure false
  | .either a b => do if ← holds c e a then pure true else holds c e b

def allowed (c : ConstantsAt) (e : Conditions.Env) : List Clause → Option Bool
  | [] => some true
  | a::as => do if ← holds c e a then allowed c e as else pure false

-- A value dimension can occur repeatedly or below other type
-- constructors. The key uses the ordinary target constant encoding.
structure Dimension where
  name : String
  occurrences : List Inference.Origin

-- Signature templates are instantiated at a hypothetical substitution,
-- not looked up in a table restricted to the procedures emitted. The
-- native conversion distances are for individual operands at the given
-- destination. The original actual syntax is shared by every trial.
structure Input where
  target : Choices.Target
  tags : TypeTokens
  layouts : Layouts
  group : Ranking.Group
  typing : Callee → TypeInputs
  -- Binder order belongs to the lexical declaration. The declaration
  -- can interleave type binders, extents and explicit static arguments.
  order : Site → List String
  dimensions : Site → List Dimension
  extent : Nat → Value
  uniqueExtent : ∀ {x y}, extent x = extent y → x = y
  surrounding : Site → Lexical Ground
  clauses : Site → List Clause
  constants : ConstantsAt

-- A substitution is an environment, even if a native checker happened
-- to discover two of the binders in a different order.
def sameKey (x y : Callee) :=
  x.1 = y.1 ∧ x.2.Perm y.2

def frame (a : Input) (k : Callee) (env : Lexical Ground) :=
  let d := a.group.declaration k
  let names := d.typeInputs ++ (a.group.scheme k).implicitTypes.map Inference.Pattern.name
  ∃ localTypes, env = localTypes :: a.surrounding k.1 ∧
    localTypes.map Prod.fst = names ∧
    ∀ b ∈ localTypes, k.2.lookup ("$" ++ b.1) = some (a.tags.token b.2)

def bounds (a : Input) (k : Callee) (view : Variadic.View) :=
  let d := a.group.declaration k
  let s := a.group.scheme k
  let dims := a.dimensions k.1
  let explicit := d.erased.map (fun x => if d.typeInputs.contains x then "$" ++ x else x)
  let implicitNames := s.implicitTypes.map (fun x => "$" ++ x.name)
  let names := (explicit ++ implicitNames ++ dims.map Dimension.name).eraseDups
  k.2.map Prod.fst = a.order k.1 ∧ (a.order k.1).Perm names ∧
  (dims ≠ [] → s.valueDimensions) ∧
  ∃ gs slots, associate d view.call = some gs ∧
    Application.place (gs.map Group.original) view.raw = some slots ∧
    ∀ dim ∈ dims, dim.occurrences ≠ [] ∧
      ∃ len, k.2.lookup dim.name = some (a.extent len) ∧
        ∀ pos ∈ dim.occurrences, ∃ el,
          Inference.derive a.layouts d s slots pos = some (.fixed len el) ∧
          Inference.read a.layouts d (.input pos) = some (.fixed len el)

-- Derive the variadic view before projecting generic uses. In particular,
-- a supplied but inconsistent cached view cannot hide a competitor.
-- The native conversion table is the one for the written operands.
-- Its failure denotes an actual failed conversion, not missing evidence.
def applicable (a : Input) (member : Choices.Member) (p : Conditions.Proposal) :=
  let g := a.group
  let k := p.header.key
  let d := g.declaration k
  Choices.accepts k member ∧ d.original.key = k ∧ frame a k p.types ∧
    ∃ v, Ranking.candidate g k = some v ∧ bounds a k v ∧
      Ranking.conforms d (g.scheme k) v (g.native k) ∧
      Inference.Binds a.tags a.layouts d (g.scheme k) v.raw v.call p.types ∧
      Instantiates a.tags d v.call (a.typing k) p

def condition (a : Input) (p : Conditions.Proposal) :=
  let k := p.header.key
  allowed a.constants ⟨p.types,p.bindings,k⟩ (a.clauses k.1)

-- A group in the lexical catalog lists declaration sites. An empty
-- substitution there identifies a template, not a demand for a
-- monomorphic result. A direct value or an already instantiated member
-- keeps its exact key. The formal order in bounds forces the empty
-- substitution for an ordinary (non-polymorphic) declaration.
def alternatives (target : Choices.Target) : List Choices.Member :=
  match target with
  | .direct k => [.fixed k]
  | .named _ _ d _ _ =>
    (Choices.visible d).map fun
      | .fixed (id,[]) => .single id
      | m => m

-- There is no depth or list-order heuristic. Check all possible
-- instantiations of each visible member. Require evidence of every
-- clause result needed for a decision. Different derivations of the
-- same instance must agree on its signature and filtering.
def coherent (a : Input) :=
  ∀ m ∈ alternatives a.target, ∀ p q, applicable a m p → applicable a m q →
    sameKey p.header.key q.header.key →
    p.header = q.header ∧ condition a p = condition a q

def complete (a : Input) (live : List Callable.Header) :=
  coherent a ∧
  (live.map Linking.Head.key).Pairwise (fun x y => ¬sameKey x y) ∧
  (∀ m ∈ alternatives a.target, ∀ p, applicable a m p →
    ∃ b, condition a p = some b ∧ (b = true ↔ p.header ∈ live)) ∧
  (∀ h ∈ live, ∃ m ∈ alternatives a.target, ∃ p,
    applicable a m p ∧ p.header = h ∧ condition a p = some true)

-- The target-feature baseline uses only candidates that survived the
-- constraints. Tied maxima have no selected declaration.
def best (a : Input) (live : List Callable.Header) :=
  let top := (live.map fun h => (a.group.native h.key).features).foldl max 0
  let points := fun (h : Callable.Header) => Ranking.score a.group top h.key
  live.filter fun h => live.all fun other => points other ≤ points h

def selects (a : Input) (h : Callable.Header) :=
  ∃ live, complete a live ∧ best a live = [h]

def rejects (a : Input) :=
  ∃ live, complete a live ∧ (best a live).length ≠ 1

-- Recursive bodies refer to the actual specialization key. A query
-- can consult its interface without recursively entering the body.
-- On re-entry the very same complete substitution selects the same
-- entry in the program's table, never a fresh synthetic declaration.
def link (heads : Callee → Option Callable.Header) (a : Input) (k : Callee) :=
  ∃ h, selects a h ∧ sameKey k h.key ∧ heads k = some h ∧
    ∀ j other, heads j = some other → sameKey j k → j = k

end Production.Standard.General.Spec.Selection
