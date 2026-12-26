import P3GeneralSourceTypeEquality
import P3GeneralPermissions
import P3GeneralOption
import P3GeneralApplication
import P3GeneralParameterUse
import P3GeneralUntyped
import P3GeneralSourceOperators

/- The boundary between an expression and its consumer. Positions are
   result positions, not syntax nodes. In particular, conversion never
   splits a producer into several evaluations. -/
namespace Production.Standard.General.Spec
open PartC Source
set_option autoImplicit false

-- Native facts concern just one Odin operand, in the selected target
-- configuration. A literal has not been rounded to its default type.
inductive Literal where
  | scalar (x : Untyped.Scalar)
  | text (bytes : List UInt8)
  | nil
  | native (kind : String) (value : PartC.Value)

structure Native where
  defaultType : Literal → Option Ground
  literalFits : Literal → Ground → Prop
  -- Ordinary Odin assignment conversions on already typed values.
  -- On named callable types this tests native identity/representation.
  -- Thor callback capabilities are checked independently below.
  assignable : Ground → Ground → Prop
  -- Underlying layout of a resolved declared type. Do not erase
  -- distinctness when comparing types or constructing a result.
  layout : Callee → Ground
  integerLayout : Ground → Option Integer
  bitSetKey : Ground → Option Ground

def underlying (n : Native) : Ground → Ground
  | .declared k => n.layout k
  | t => t

def arrow (n : Native) (ty : Ground) : Option (Signature Ground) :=
  match underlying n ty with
  | .callable pureFn convention inputs outputs => some ⟨pureFn,convention,inputs,outputs⟩
  | _ => none

-- Conversion cannot erase required caller metadata, weaken a callback's
-- permission contract or turn an ordinary proc into a checked fn.
def compatible (n : Native) (src dst : Ground) : Prop :=
  src = dst ∨
    (Raw.numberKind dst = none ∧
    match arrow n src, arrow n dst with
    | some a, some b => ParameterUse.Forwards b a ∧
        (n.assignable src dst ∨ (src = a.key ∧ dst = b.key))
    | _,_ => n.assignable src dst)

-- A source constant can remain untyped until the outermost consumer.
-- typeArg and blank are not values. In particular a blank on a failure
-- path is not a default-initialized success payload.
def materializes (n : Native) (x : Literal) (t : Ground) : Prop :=
  match Raw.numberKind t with
  | none => n.literalFits x t
  | some k => match x with
    | .scalar s => ∃ q, Untyped.number s = some q ∧ (k = .rational ∨ q.den = 1)
    | _ => False

inductive Supply where
  | untyped (x : Literal)
  | typed (ty : Ground) (role : Wiring.Role)

inductive Need where
  | value (expected : Option Ground) (constantOnly : Bool := false)
  | typeArg
  | place (address write : Bool)
  | destination                 -- writable, or the discard destination

inductive Implicit where
  | load (ty : Ground)
  | materialize (x : Literal) (ty : Ground)
  | convert (src dst : Ground)

structure Edge where
  ty : Ground
  role : Wiring.Role
  steps : List Implicit := []

def Edge.output (x : Edge) := (x.ty,x.role)

def loadAt (ty : Ground) : Wiring.Role → List Implicit
  | .place .. => [.load ty]
  | _ => []

-- This relation is on *one* boundary. No user-defined body, effects
-- or parent answer can be passed to the inherited conversion rules.
inductive Connect (n : Native) : Need → Supply → Edge → Prop where
  | literal {x} {want : Option Ground} {t c} :
      want.orElse (fun _ => n.defaultType x) = some t → materializes n x t →
      Connect n (.value want c) (.untyped x) ⟨t,.constant,[.materialize x t]⟩
  | data {src} {role : Wiring.Role} {want : Option Ground} {c : Bool} :
      (role = .value ∨ role = .constant ∨ ∃ a w, role = .place a w) →
      (c = true → role = .constant) →
      compatible n src (want.getD src) →
      Connect n (.value want c) (.typed src role)
        ⟨want.getD src, if role = .constant then .constant else .value,
         loadAt src role ++ (if src = want.getD src then [] else [.convert src (want.getD src)])⟩
  | typeArg (ty) : Connect n .typeArg (.typed ty .typeArg) ⟨ty,.typeArg,[]⟩
  | place {ty} {a w addr write : Bool} : (addr → a) → (write → w) →
      Connect n (.place addr write) (.typed ty (.place a w)) ⟨ty,.place a w,[]⟩
  | write (ty a) : Connect n .destination (.typed ty (.place a true)) ⟨ty,.place a true,[]⟩
  | blank (ty) : Connect n .destination (.typed ty .blank) ⟨ty,.blank,[]⟩

-- Keep operand boundaries even for empty result packs. A context
-- expecting separate arguments uses singleton demands. A splice splits
-- the same demand according to actual widths, before any conversions.
inductive Pack (n : Native) : List Need → List Supply → List Edge → Prop where
  | nil : Pack n [] [] []
  | cons {d ds s ss e es} :
      Connect n d s e → Pack n ds ss es → Pack n (d::ds) (s::ss) (e::es)

inductive Groups (n : Native) :
    List (List Need) → List (List Supply) → List (List Edge) → Prop where
  | nil : Groups n [] [] []
  | cons {d ds s ss e es} :
      Pack n d s e → Groups n ds ss es → Groups n (d::ds) (s::ss) (e::es)

def splice (n : Native) (ds : List Need) (xs : List (List Supply)) (es : List (List Edge)) :=
  ∃ parts, List.flatten parts = ds ∧ Groups n parts xs es

def separate (n : Native) (ds : List Need) (xs : List (List Supply)) (es : List (List Edge)) :=
  Groups n (ds.map fun d => [d]) xs es

def outputs (ts : List Ground) := ts.map fun t => Need.value (some t)

-- For ordinary assignment resolve the places before forming the RHS.
-- A blank has no expected type, but it consumes a result. Return the
-- same mask for the lazy defaults of any embedded optional operation.
structure Demand where
  need : Need
  discard : Bool := false

def destination (x : Edge) : Option Demand :=
  match x.role with
  | .blank => some ⟨.value none,true⟩
  | .place _ true => some ⟨.value (some x.ty),false⟩
  | _ => none

def assignment (n : Native) (lhs rhs : List (List Supply))
    (places values : List (List Edge)) (ds : List Demand) :=
  lhs ≠ [] ∧ separate n (lhs.map fun _ => .destination) lhs places ∧
  places.flatten.mapM destination = some ds ∧ splice n (ds.map Demand.need) rhs values

-- The enclosing split, rather than the index of the expression in a
-- comma list, determines the mask. Rejected positions have no term.
def fallback (ds : List Demand) (payload : List Ground) (defaults : List (Option Ground)) :=
  Optional.matchesMask payload (ds.map Demand.discard) defaults = true

-- One pack per expression, one pass over the returned values, before
-- evaluating the next child. Each load, conversion and materialization
-- is a native action on this operand in the then-current store.
open Control
variable {α : Type}
structure Actions (α : Type) where
  read : Ground → α → Term α
  cast : Ground → Ground → α → Term α
  literal : Literal → Ground → Term α

-- Only dynamic edges consume a result of the runtime producer.
-- Source literals are materialized in their original expression, with
-- no phantom runtime argument. Static-only ports use no runtime edge.
def adapt (a : Actions α) (x : α) : List Implicit → Term α
  | [] => values [x]
  | op::more =>
    let action := match op with
      | .load t => a.read t x
      | .convert s t => a.cast s t x
      | .materialize .. => Choice.bad
    .bind action fun
      | [v] => adapt a v more
      | _ => Choice.bad

def distribute (a : Actions α) : List Edge → List α → Term α
  | [],[] => skip
  | ⟨_,.typeArg,[]⟩ :: rest,xs => distribute a rest xs
  | ⟨_,_,[.materialize lit t]⟩ :: rest,xs =>
    Control.ordered [a.literal lit t,distribute a rest xs]
  | e::rest,x::xs => Control.ordered [adapt a x e.steps,distribute a rest xs]
  | _,_ => Choice.bad

def receive (a : Actions α) (edges : List Edge) (producer : Term α) : Term α :=
  .bind producer (distribute a edges)

end Production.Standard.General.Spec
