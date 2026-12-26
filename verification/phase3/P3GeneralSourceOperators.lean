import P3GeneralSourceTypeEquality
import P3GeneralHostScalar

/- Ordinary scalar operations after resolution. Infer the common operand
   type separately from the result. A comparison returns bool without
   converting its numeric inputs to bool. -/
namespace Production.Standard.General.Source.Raw
open PartC (Site)
open Resolved.Core Control
set_option autoImplicit false

def numberKind : Ground → Option Numbers.Kind
  | .native s => Numbers.Kind.read s
  | _ => none

def numericType (k : Numbers.Kind) := Ground.native k.name

@[simp] theorem numberRoundTrip (k : Numbers.Kind) : numberKind (numericType k) = some k := by
  cases k <;> rfl

namespace ScalarOp

inductive Action where
  | strict (op : Operation)
  | construct (kind : Numbers.Kind) (swap : Bool)
  | callbackEqual (positive : Bool)
  | logic (both : Bool)
  | select
  | identity
  | negateInt (minus : Operation) (zero : Item)

structure OperationAt where
  atUse : Site
  action : Action
  inputs : List Ground
  output : Ground

def fixedWidth : Ground → Option WordType
  | .native name => WordType.read name
  | _ => none

-- Machine integers, fixed-width integers and floating-point values
-- already have distinct representations in the shared operations.
def primitive (fixed : Bool) (op : Calls.Op) : Operation :=
  if fixed then match op with
    | .add => .scalar (.calculate "+")
    | .sub => .scalar (.calculate "-")
    | .mul => .scalar (.calculate "*")
    | _ => .binary op
  else .binary op

def number : Ground → Bool
  | .native s => ["int","f16","f32","f64"].contains s || (WordType.read s).isSome
  | _ => false

def unary (p : Site) (op : String) (ty : Ground) : Option OperationAt := do
  if let some k := numberKind ty then
    guard (op == "+" || op == "-" || (op == "~" && k == .integer))
    return ⟨p,.strict (.exactOp (.unary op)),[ty],ty⟩
  let how ← match op,ty with
    | "!",.native "bool" => some (.strict .negate)
    | "-",.native "int" => some (.negateInt (.binary .sub) (.data (.number 0)))
    | "-",_ =>
      if let some w := fixedWidth ty then
        some (.negateInt (primitive true .sub) (.nativeWord w 0))
      else if number ty then some (.strict .floatNeg) else none
    | "+",_ => if number ty then some .identity else none
    | _,_ => none
  return ⟨p,how,[ty],ty⟩

def boolean := Ground.native "bool"

def binary (p : Site) (op : String) (ty : Ground) : Option OperationAt := do
  if let .callable .. := ty then
    guard (op == "==" || op == "!=")
    return ⟨p,.callbackEqual (op == "=="),[ty,ty],boolean⟩
  if let some k := numberKind ty then
    let comparison := ["==","!=","<","<=",">",">="].contains op
    guard (comparison || ["+","-","*","/","%","%%","**"].contains op ||
      (k == .integer && ["&","&~","|","~","<<",">>"].contains op))
    return ⟨p,.strict (.exactOp (.binary op)),[ty,ty],if comparison then boolean else ty⟩
  if op == "&&" || op == "||" then
    guard (ty = boolean)
    return ⟨p,.logic (op == "&&"),[ty,ty],boolean⟩
  if op == "/" || op == "%" then
    guard (ty == .native "int" || (fixedWidth ty).isSome)
    return ⟨p,.strict (.scalar (.calculate op)),[ty,ty],ty⟩
  let k ← Calls.infixOp op
  -- Use the ordinary byte comparison for inline strings and live
  -- string headers. Comparing the address or the length is insufficient.
  guard (number ty || (ty == boolean && [Calls.Op.eq,.ne].contains k) ||
    (ty == .native "string" && [Calls.Op.eq,.ne,.lt,.le,.gt,.ge].contains k))
  let output := if [Calls.Op.add,.sub,.mul].contains k then ty else boolean
  return ⟨p,.strict (primitive (fixedWidth ty).isSome k),[ty,ty],output⟩

-- Context flows to an untyped argument. Already typed inputs can only
-- widen to a fraction, or keep their kind. A pair must be integral.
def construct (p : Site) (k : Numbers.Kind) (args : List (Option Ground)) (swap : Bool) :
    Option OperationAt := do
  guard ((!swap && args.length == 1) || (k == .rational && args.length == 2))
  let accept := if args.length == 2 then Numbers.Kind.integer else k
  let inputs ← args.mapM fun arg => do
    let t := arg.getD (numericType accept)
    guard (t == numericType accept || t == numericType .integer ||
      t == .native "int" || (fixedWidth t).isSome)
    return t
  return ⟨p,.construct k swap,inputs,numericType k⟩

def part (p : Site) (field : String) : Option OperationAt := do
  guard (field == "numerator" || field == "denominator")
  return ⟨p,.strict (.exactOp (.part field)),[numericType .rational],numericType .integer⟩

def build (p : Site) (k : Numbers.Kind) (swap : Bool) (vs : List Item) : Term Item :=
  let cast := fun v => match v with
    | Item.big _ => some v
    | _ => match operations.prim p (.exactOp .fromInt) [v] with
      | .finish (.normal [x]) => some x
      | _ => none
  -- Routing is after evaluation in source order, including when the
  -- denominator was written first.
  match (if swap then vs.reverse else vs).mapM cast with
  | some [.big a] => if a.kind == k then values [.big a]
    else operations.prim p (.exactOp .rational) [.big a]
  | some [a,b] => operations.prim p (.exactOp .fraction) [a,b]
  | _ => Resolved.malformed "exact constructor arguments"

theorem reverseFraction (p : Site) (n d : Item) :
    build p .rational true [d,n] = build p .rational false [n,d] := rfl

-- A copy retains the same target. Compare declaration identities,
-- never the ordinal in a particular cell's private encoding.
def compareTargets (positive : Bool) : List Item → Option Item
  | [.callback x,.callback y] => some (.data (.flag ((x == y) == positive)))
  | _ => none

def run (op : OperationAt) (xs : List (Term Item)) : Term Item :=
  match op.action,xs with
  | .callbackEqual positive,_ => .bind (Control.ordered xs) fun args =>
    match compareTargets positive args with
    | some v => values [v]
    | none => Resolved.malformed "callback comparison"
  | .construct k swap,_ => .bind (Control.ordered xs) (build op.atUse k swap)
  | .strict prim,_ => .bind (Control.ordered xs) (operations.prim op.atUse prim)
  | .identity,[x] => x
  | .negateInt minus zero,[x] => .bind x (fun vs =>
    operations.prim op.atUse minus (zero :: vs))
  | .logic true,[x,y] => branch operations.truth x y (values [.data (.flag false)])
  | .logic false,[x,y] => branch operations.truth x (values [.data (.flag true)]) y
  | .select,[x,y,z] => branch operations.truth x y z
  | _,_ => Resolved.malformed "scalar operation arity"

theorem short {op : OperationAt} {b : Bool} (choice : op.action = .logic b)
    {p : Project Item} {x h n xs k j}
    (first : Runs p x h n xs (.normal [.data (.flag (!b))]) k j) (y) :
    Runs p (run op [x,y]) h n xs (.normal [.data (.flag (!b))]) k j := by
  rw [← List.append_nil xs]
  cases b <;> simp only [run,choice] <;> refine Control.selected first ?_ <;>
    exact Control.finish _ _ _

end ScalarOp

namespace Operand
-- Apply a contextual pack per operand, before operation selection.
-- Never zip away a missing or extra result, even for a zero-result call.
def applyPacks {α β : Type} : List (β → Option α) → List β → Option (List α)
  | [],[] => some []
  | f::fs,p::ps => do return (← f p) :: (← applyPacks fs ps)
  | _,_ => none

theorem partition {α β : Type} {fs : List (β → Option α)} {ps terms}
    (hit : applyPacks fs ps = some terms) :
    fs.length = ps.length ∧ terms.length = ps.length := by
  induction fs generalizing ps terms with
  | nil => cases ps <;> simp [applyPacks] at hit <;> simp [← hit]
  | cons f fs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      simp only [applyPacks,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨_,_,_,good,rfl⟩ := hit
      simp [ih good]

end Operand

namespace Compile
-- Observe a scalar guard only from literals and already completed
-- applications. Reuse the selected primitive. A guard read never calls a
-- procedure, allocates a slot or substitutes a sample runtime parameter.
def scalar (op : ScalarOp.OperationAt) (args : List (Ground → Option Item)) : Option Item := do
  let vs := Operand.applyPacks args op.inputs
  match op.action,args with
  | .callbackEqual positive,_ => ScalarOp.compareTargets positive (← vs)
  | .logic both,[x,y] =>
    let .data (.flag b) ← x ScalarOp.boolean | none
    if b == both then y ScalarOp.boolean else return .data (.flag b)
  | .select,[x,y,z] =>
    let .data (.flag b) ← x ScalarOp.boolean | none
    (if b then y else z) op.output
  | .identity,[x] => x op.output
  | .negateInt minus zero,[x] =>
    let .finish (.normal [a]) := operations.prim op.atUse minus [zero,← x op.output] | none
    return a
  | .construct k swap,_ =>
    let .finish (.normal [a]) := ScalarOp.build op.atUse k swap (← vs) | none
    return a
  | .strict p,_ =>
    let .finish (.normal [a]) := operations.prim op.atUse p (← vs) | none
    return a
  | _,_ => none

end Compile
end Production.Standard.General.Source.Raw
