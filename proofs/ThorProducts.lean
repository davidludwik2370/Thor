import ThorCompose

/- Products after resolution. A leaf carries a full projection path and a
   nominal type identity. Fixed arrays supply one subtree per element and
   an explicit padding declaration supplies no observable fields. Scalar
   operations must already be defined at the chosen leaf types. -/
namespace ThorProducts
open ThorSemantics ThorCompose

structure Field where
  path : List String
  ty : String
  deriving DecidableEq

inductive Shape where
  | padding
  | leaf (f : Field)
  | group (left right : Shape)

abbrev Rows := List (Field × Int)
abbrev Operand := Field → Int
abbrev Eval := Field → Plan Int

-- The source visits the declaration tree and joins the subtree results.
def walk (op : Eval) : Shape → Action Rows
  | .padding => done []
  | .leaf f => ThorSemantics.bind ((op f).run false) fun x => done [(f,x)]
  | .group l r => ThorSemantics.bind (walk op l) fun xs =>
      ThorSemantics.bind (walk op r) fun ys => done (xs ++ ys)

-- The generated initializer has a flat list of projections. The emitter
-- builds the suffix first. Execution must still start at the *first* leaf.
def projections : Shape → List Field → List Field
  | .padding, rest => rest
  | .leaf f, rest => f :: rest
  | .group l r, rest => projections l (projections r rest)

def fill (op : Eval) : List Field → Rows → Action Rows
  | [], acc => done acc.reverse
  | f::fs, acc => ThorSemantics.bind ((op f).run true) fun x => fill op fs ((f,x)::acc)

private theorem assoc (x : Action α) (k : α → Action β) (h : β → Action γ) :
    ThorSemantics.bind (ThorSemantics.bind x k) h =
    ThorSemantics.bind x (fun v => ThorSemantics.bind (k v) h) :=
  funext (associate x k h)

private theorem first (x : α) (f : α → Action β) : ThorSemantics.bind (done x) f = f x := rfl

theorem suffix (op : Eval) (t : Shape) (rest : List Field) (acc : Rows) :
    fill op (projections t rest) acc =
    ThorSemantics.bind (walk op t) (fun vs => fill op rest (vs.reverse ++ acc)) := by
  induction t generalizing rest acc with
  | padding => rfl
  | leaf f => simp only [projections,fill,compose,walk,assoc,first]; rfl
  | group l r il ir =>
    simp only [projections,il,ir,walk,assoc,first,List.reverse_append,List.append_assoc]

theorem traversal (op : Eval) (t : Shape) :
    fill op (projections t []) [] = walk op t := by
  rw [suffix]
  funext s
  simp only [ThorSemantics.bind,fill,done,List.append_nil,List.reverse_reverse]
  cases walk op t s with | mk x _ => cases x <;> rfl

-- Both projections use frozen operand values. Save the selected address,
-- evaluate the right operand, then read the current left value. A failed
-- operand or field must prevent the final store.
structure Update where
  place : Plan Nat
  rhs : Plan Operand
  read : Nat → Plan Operand
  fieldOp : Field → Int → Int → Plan Int
  store : Nat → Rows → Plan Unit

def source (u : Update) (t : Shape) : Cmd :=
  ThorSemantics.bind (u.place.run false) fun i =>
  ThorSemantics.bind (u.rhs.run false) fun y =>
  ThorSemantics.bind ((u.read i).run false) fun x =>
  ThorSemantics.bind (walk (fun f => u.fieldOp f (x f) (y f)) t) fun vs =>
  (u.store i vs).run false

def target (u : Update) (t : Shape) : Cmd :=
  ThorSemantics.bind (u.place.run true) fun slot =>
  ThorSemantics.bind (u.rhs.run true) fun tmp =>
  ThorSemantics.bind ((u.read slot).run true) fun current =>
  ThorSemantics.bind (fill (fun f => u.fieldOp f (current f) (tmp f)) (projections t []) []) fun vs =>
  (u.store slot vs).run true

theorem compound (u : Update) (t : Shape) : target u t = source u t := by
  simp only [source,target,compose,traversal]

end ThorProducts
