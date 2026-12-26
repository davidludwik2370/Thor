import P3GeneralSpecPorts
import P3GeneralArithmetic
import P3Choice

/- Operator selection is on source types before representation. An
   untyped operand can acquire the other operand's type. A typed one
   cannot silently be changed to make the operation fit. -/
namespace Production.Standard.General.Spec.Operators
open PartC Source Control
set_option autoImplicit false

def fixedType : Supply → Option Ground
  | .untyped _ => none
  | .typed t _ => some t

def constant : Supply → Bool
  | .untyped _ | .typed _ .constant => true
  | _ => false

def contextual (op : String) (expected : Option Ground) :=
  if ["==","!=","<","<=",">",">="].contains op then none else expected

-- Floating and native leaf membership and the native operation's
-- return type are target Odin facts. A composite with pointers,
-- strings, unions, procedure fields or bit fields isn't an atomic
-- arithmetic operand, even where Odin permits equality.
structure Facts where
  float : Ground → Bool
  -- native arithmetic scalars, bool, bit sets, SIMD, complex,
  -- quaternion and matrix types
  atomic : Ground → Bool
  result : String → List Ground → Option Ground

def fieldOp (op : String) :=
  ["+","-","*","/","&","|","~","&~","<<",">>","**"].contains op

def scalarPower (n : Native) (f : Facts) (t : Ground) :=
  (n.integerLayout t).isSome || f.float t

def leaf (n : Native) (f : Facts) (op : String) (unary : Bool) (t : Ground) : Bool :=
  if op == "**" then !unary && scalarPower n f t
  else if unary then op == "~" && f.result op [t] == some t
  else fieldOp op && f.result op [t,t] == some t &&
    (!["<<",">>"].contains op || (n.integerLayout t).any (!·.signed))

-- Least relation, so a recursive nominal reference cannot justify
-- its own eligibility. Preserve native fixed-array operations when
-- defined. Shifts and powers always pair the corresponding elements.
def splitArray (f : Facts) (op : String) (unary : Bool) (t : Ground) :=
  ["<<",">>","**"].contains op ||
    f.result op (if unary then [t] else [t,t]) != some t

abbrev Layout := Arithmetic.Layout Ground
mutual
inductive Shape (n : Native) (f : Facts) (op : String) (unary : Bool) :
    Ground → Layout → Prop where
  | atom {t} : f.atomic t → leaf n f op unary t →
      Shape n f op unary t (.atom t)
  | array {t len el lay} : underlying n t = .fixed len el →
      Shape n f op unary el lay →
      Shape n f op unary t (if splitArray f op unary t then .array len lay else .atom t)
  | record {t fields parts} : underlying n t = .aggregate "struct" fields →
      Fields n f op unary fields parts →
      Shape n f op unary t (.record parts)
inductive Fields (n : Native) (f : Facts) (op : String) (unary : Bool) :
    List (String × Ground) → List Layout → Prop where
  | nil : Fields n f op unary [] []
  | pad {t xs ys} : Fields n f op unary xs ys →
      Fields n f op unary (("_",t)::xs) (.padding::ys)
  | member {a t lay xs ys} : a ≠ "_" → Shape n f op unary t lay →
      Fields n f op unary xs ys →
      Fields n f op unary ((a,t)::xs) (lay::ys)
end

-- A contextual brace literal is checked under t at its own node.
-- Already typed operands must agree even when their layouts coincide.
def paired (n : Native) (op : String) (expected : Option Ground)
    (x y : Supply) (t : Ground) (a b : Edge) :=
  Arithmetic.common (fixedType x) (fixedType y) (contextual op expected) = some t ∧
  Connect n (.value (some t)) x a ∧ Connect n (.value (some t)) y b

def fieldwise (n : Native) (f : Facts) (op : String) (t : Ground)
    (args : List Supply) (es : List Edge) (layout : Layout) :=
  (∃ fs, underlying n t = .aggregate "struct" fs) ∧
  (args.length = 2 ∧ fieldOp op ∨ args.length = 1 ∧ op = "~") ∧
  (∀ x ∈ args, (fixedType x).getD t = t) ∧
  Pack n (args.map fun _ => Need.value (some t)) args es ∧
  Shape n f op (args.length == 1) t layout

-- Field projections and reconstruction follow exactly the same
-- layout. Empty and padding positions do not fetch a source field.
variable {α : Type}
def expand (layout : Layout) (read : Layout → α → List α)
    (build : Layout → List α → α) (compute : Ground → α → α → Term α)
    (left right : Term α) :=
  Arithmetic.binary left right fun x y =>
    match Arithmetic.leaves (fun _ => true) layout with
    | none => Choice.bad
    | some ts => .bind (Arithmetic.combine compute ts (read layout x) (read layout y))
        fun fields => values [build layout fields]

-- A concrete typed operand wins. Without one, exact syntax retains
-- its native numeric promotion until an enclosing context is known.
def numericDefault (x y : Supply) : Option Ground :=
  match x,y with
  | .untyped (.scalar a), .untyped (.scalar b) => do
    guard ((Untyped.number a).isSome && (Untyped.number b).isSome)
    match a,b with
    | .whole _,.whole _ => pure (.native "int")
    | _,_ => pure (.native "f64")
  | _,_ => none

def power (n : Native) (f : Facts) (expected : Option Ground)
    (x y : Supply) (knownExponent : Option Int) (t : Ground) (a b : Edge) :=
  paired n "**" (expected <|> numericDefault x y) x y t a b ∧
  scalarPower n f t ∧ ((n.integerLayout t).isSome →
    (constant y = knownExponent.isSome) ∧
    (∀ i, y = .untyped (.scalar (.whole i)) → knownExponent = some i) ∧
    Arithmetic.legalExponent knownExponent)

-- Apply independently of bounds or assertion settings, including to
-- each integer field. Nonnegative integer powers use native-width
-- multiplication. The floating case uses core:math.pow.
def powerValue (site : Site) (k : Integer) (x y : BitVec (k.remaining+1)) :=
  Arithmetic.pow k.signed site x y

-- A typed exact operand or exact destination selects the logical
-- operation before literal children are defaulted. In particular,
-- Rational division of two literals remains a fraction.
def logical (n : Native) (site : Site) (op : String) (expect : Option Ground)
    (x y : Supply) (t : Ground) (a b : Edge) (result : Raw.ScalarOp.OperationAt) :=
  (Raw.numberKind t).isSome ∧ paired n op expect x y t a b ∧
  Raw.ScalarOp.binary site op t = some result

-- Neither repetition nor sequence concatenation has a runtime
-- variant. The arguments below are obtained from child constants,
-- never by evaluating an arbitrary expression to see if it is fixed.
structure Text where
  bytes : List UInt8
  ty : Option Ground

def Text.supply (x : Text) : Supply :=
  match x.ty with
  | none => .untyped (.text x.bytes)
  | some t => .typed t .constant

def repetition (n : Native) (s : Text) (countType : Option Ground) (k : Int) :
    Option Text := do
  guard (s.ty.all (fun t => underlying n t == .native "string"))
  guard (countType.all (fun t => (n.integerLayout t).isSome))
  let out ← Constants.times ⟨s.bytes.map UInt8.toNat,none⟩ k
  return {s with bytes := out.bytes.map Nat.toUInt8}

-- A signature that has no instantiation yet must have a literal
-- repeat count or exponent in range. A concrete body needs no such
-- restriction. The normal byte/representation limits still apply.
def signatureLimit (unresolved : Bool) (k : Option Int) :=
  !unresolved || k.any fun v => 0 ≤ v && v ≤ 128

def sequenceType (n : Native) (x : Supply) (s : Collection.Literal Ground α) :=
  constant x ∧ ∃ t, fixedType x = some t ∧
    match s.kind with
    | .array el => underlying n t = .fixed s.items.length el
    | .slice id el => t = id ∧ underlying n t = .slice el

def joined (n : Native) (x y : Supply) (l r out : Collection.Literal Ground α)
    (result : Ground) :=
  sequenceType n x l ∧ sequenceType n y r ∧
  Collection.concatenate (some l) (some r) = some out ∧
  result = match out.kind with
    | .array el => .fixed out.items.length el
    | .slice id _ => id

-- First select syntax and operator family, then check its premises.
-- An invalid Thor operator never falls back to a native operation.
-- Neither comparison nor multiplication of two native numbers
-- acquires an extension on the strength of the result type alone.
inductive Mode where
  | native | times (textFirst : Bool) | join | record | sets
  | logical | power | literalPower
  deriving DecidableEq

def stringLike (n : Native) : Supply → Bool
  | .untyped (.text _) => true
  | .typed t _ => underlying n t == .native "string"
  | _ => false

def select (n : Native) (op : String) (want : Option Ground) (a b : Supply) : Mode :=
  let hinted := fixedType a <|> fixedType b <|> contextual op want
  if op == "++" then .join
  else if op == "*" && (stringLike n a || stringLike n b) then .times (stringLike n a)
  else if hinted.any (fun t => (Raw.numberKind t).isSome) then .logical
  else match hinted.map (underlying n) with
    | some (.aggregate "struct" _) => if fieldOp op then .record else .native
    | some (.set _) => .sets
    | _ =>
      if op != "**" then .native
      else match a,b with
      | .untyped (.scalar (.whole _)),.untyped (.scalar (.whole _)) =>
        if hinted.isNone || hinted.any (fun t => (n.integerLayout t).isSome)
        then .literalPower else .power
      | _,_ => .power

def literalPower (x y : Int) : Option Supply := do
  return .untyped (.scalar (.whole (← Production.Standard.Choice.exactPower x y)))

end Production.Standard.General.Spec.Operators
