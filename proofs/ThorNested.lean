import ThorFields

/- A resolved expression tree. The environment supplies effectful leaves.
   Operators over aggregates work on ordered cells, not byte layouts.
   These equations are independent of whether the project reader can
   currently recover the tree from a particular pair of token streams. -/
namespace ThorNested
open ThorSemantics
abbrev Value := ThorExpr.Value

structure Env where
  scalar : ThorExpr.Env
  base : Nat → Action View
  visit : Nat → ThorControl.Visit

inductive Expr where
  | leaf (id : Nat)
  | one (op : ThorExpr.Op) (x : Expr)
  | two (op : ThorExpr.Op) (x y : Expr)
  | branch (g : Nat) (yes no : Expr)
  | atIndex (base : Nat) (i : Expr)
  | collect (visit : Nat) (xs : Expr)
  deriving DecidableEq

def singleton : Value → Action Int
  | [i] => done i
  | _ => stop .rejected

-- Store the evaluated left operand, not an expression that can be rerun.
def save (l r : Action Value) (k : List Value → Action Value) : Action Value :=
  fun s => match l s with
  | (.error e, t) => (.error e,t)
  | (.ok a,t) => match r t with
    | (.error e,u) => (.error e,u)
    | (.ok b,u) => k [a,b] u

-- A saved base retains its generation. Contents are fetched only after the
-- subscript has been evaluated, in the resulting world.
def fetch (base : Action View) (i : Action Value) : Action Value := fun s =>
  match base s with
  | (.error e,t) => (.error e,t)
  | (.ok v,t) => match i t with
    | (.error e,u) => (.error e,u)
    | (.ok [j],u) => ThorSemantics.bind (readAt v j) (fun n => done [n]) u
    | (.ok _,u) => (.error .rejected,u)

def source (e : Env) : Expr → Action Value
  | .leaf i => e.scalar.expr i
  | .one op x => ThorSemantics.bind (source e x) (fun v => ThorExpr.applyOp false e.scalar.width op [v])
  | .two op x y => ThorSemantics.bind (source e x) fun a =>
      ThorSemantics.bind (source e y) fun b => ThorExpr.applyOp false e.scalar.width op [a,b]
  | .branch g a b => choose (e.scalar.test g) (source e a) (source e b)
  | .atIndex b i => ThorSemantics.bind
      (index (e.base b) (ThorSemantics.bind (source e i) singleton)) (fun n => done [n])
  | .collect v x => ThorSemantics.bind (source e x) (ThorControl.comprehension (e.visit v))

def target (e : Env) : Expr → Action Value
  | .leaf i => e.scalar.expr i
  | .one op x => ThorSemantics.bind (target e x) (fun v => ThorExpr.applyOp true e.scalar.width op [v])
  | .two op x y => save (target e x) (target e y) (ThorExpr.applyOp true e.scalar.width op)
  | .branch g a b => ThorSemantics.bind (e.scalar.test g) (fun flag => if flag then target e a else target e b)
  | .atIndex b i => fetch (e.base b) (target e i)
  | .collect v x => ThorSemantics.bind (target e x) (ThorControl.builder (e.visit v) [])

theorem saved (a b : Action Value) (k : List Value → Action Value) :
    save a b k = ThorSemantics.bind a (fun x => ThorSemantics.bind b (fun y => k [x,y])) := by
  funext s
  simp only [save,ThorSemantics.bind]
  rcases a s with ⟨r,t⟩
  cases r with
  | error => rfl
  | ok => simp only; rcases b t with ⟨v,u⟩; cases v <;> rfl

theorem captured (b : Action View) (i : Action Value) :
    fetch b i = ThorSemantics.bind (index b (ThorSemantics.bind i singleton)) (fun n => done [n]) := by
  funext s
  simp only [fetch,index,ThorSemantics.bind]
  rcases b s with ⟨r,t⟩
  cases r with
  | error => rfl
  | ok =>
    simp only
    rcases i t with ⟨v,u⟩
    cases v with
    | error => rfl
    | ok xs =>
      cases xs with
      | nil => rfl
      | cons x xs => cases xs <;> rfl

theorem invalidated (b : Action View) (i : Action Value) (v : View) (n : Int) (s t u : World)
    (base : b s = (.ok v,t)) (bound : i t = (.ok [n],u))
    (dead : u.heap.alive v.header.root = false) :
    fetch b i s = (.error .invalid,u) := by
  simp [fetch,base,bound,ThorSemantics.bind,retired v n u dead]

theorem compose (e : Env) (x : Expr) : target e x = source e x := by
  induction x with
  | leaf => rfl
  | one op a ia => simp only [target,source,ia,ThorExpr.sameOp]
  | two op a b ia ib => simp only [target,source,saved,ia,ib,ThorExpr.sameOp]
  | branch g a b ia ib => simp only [target,source,choose,ia,ib]
  | atIndex b i ih => simp only [target,source,ih,captured]
  | collect v x ih =>
    simp only [source,target,ih,show ThorControl.builder (e.visit v) [] =
      ThorControl.comprehension (e.visit v) from funext (ThorControl.finished _)]

-- Either branch can contain an arbitrary nested expression or leave early.
-- The surrounding scope may itself be a loop iteration or another cleanup.
theorem in_scope (e : Env) (x : Expr) (use : Value → Cmd) (cleanup : Cmd) :
    ThorStorage.deferred (ThorSemantics.bind (target e x) use) cleanup =
    scope (ThorSemantics.bind (source e x) use) cleanup := by
  rw [compose,ThorStorage.lexical]

end ThorNested
