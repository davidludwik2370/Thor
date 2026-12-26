import ThorExpr

namespace ThorSets
open ThorSemantics
abbrev Values := List Int
abbrev Keys := Int → Bool

-- Extensional observation of a set. No iteration order, ownership or
-- allocation behavior is inferred from equality of the key sets.
def insert (table : Keys) (k : Int) : Keys :=
  fun q => if q == k then true else table q

def tableOf (xs : Values) : Keys := xs.foldl insert (fun _ => false)
def members (xs : Values) : Keys := fun k => decide (k ∈ xs)

theorem populated (xs : Values) (table : Keys) (k : Int) :
    xs.foldl insert table k = (table k || decide (k ∈ xs)) := by
  induction xs generalizing table with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : k = v <;> simp [insert,h]

theorem dedup (xs : Values) : tableOf xs = members xs := by
  funext k
  simp [tableOf,populated,members]

inductive Algebra where
  | union | intersection | difference | symmetric

def algebra (op : Algebra) (a b : Keys) : Keys := fun k =>
  match op with
    | .union => decide (a k = true ∨ b k = true)
    | .intersection => decide (a k = true ∧ b k = true)
    | .difference => decide (a k = true ∧ b k ≠ true)
    | .symmetric => decide ((a k = true ∨ b k = true) ∧ ¬(a k = true ∧ b k = true))

def lookupBoth (op : Algebra) (a b : Keys) : Keys := fun k =>
  match op with
  | .union => a k || b k
  | .intersection => a k && b k
  | .difference => a k && !b k
  | .symmetric => a k != b k

theorem set_operation (op : Algebra) (a b : Keys) :
    lookupBoth op a b = algebra op a b := by
  funext k
  cases op <;> simp [lookupBoth,algebra] <;> cases a k <;> cases b k <;> decide


-- At a literal, first evaluate *all* the operands, also the duplicates.
-- A set observation makes no claim about table representation. Destruction
-- invokes the same runtime operation on the same resolved slot.
inductive Source where
  | literal (sites : List Nat)
  | member (value table : Nat) (neg : Bool)
  | count (table : Nat)
  | delete (table : Nat)
inductive Target where
  | fromValues (sites : List Nat)
  | contains (key values : Nat) (neg : Bool)
  | size (slot : Nat)
  | destroy (slot : Nat)
  deriving DecidableEq

def lower : Source → Target
  | .literal ids => .fromValues ids
  | .member v t neg => .contains v t neg
  | .count t => .size t
  | .delete t => .destroy t

inductive Observation where
  | table (keys : Keys)
  | flag (b : Bool)
  | size (n : Nat)
  | unit

structure Env where
  value : Nat → Action Int
  read : Nat → Action Keys
  cardinality : Keys → Nat
  destroy : Nat → Cmd

def source (e : Env) : Source → Action Observation
  | .literal ids => ThorSemantics.bind (ThorExpr.values e.value ids) (fun vs => done (.table (members vs)))
  | .member v t neg => ThorSemantics.bind (e.value v) fun k =>
      ThorSemantics.bind (e.read t) fun f => done (.flag (decide (f k ≠ neg)))
  | .count t => ThorSemantics.bind (e.read t) (fun f => done (.size (e.cardinality f)))
  | .delete t => ThorSemantics.bind (e.destroy t) (fun _ => done .unit)

def target (e : Env) : Target → Action Observation
  | .fromValues ids => ThorSemantics.bind (ThorExpr.push e.value [] ids) (fun vs => done (.table (tableOf vs)))
  | .contains v t neg => ThorSemantics.bind (e.value v) fun k =>
      ThorSemantics.bind (e.read t) fun f => done (.flag (if neg then !(f k) else f k))
  | .size t => ThorSemantics.bind (e.read t) (fun f => done (.size (e.cardinality f)))
  | .destroy t => ThorSemantics.bind (e.destroy t) (fun _ => done .unit)

def Sound (s : Source) (t : Target) := ∀ e, target e t = source e s

theorem replay (s : Source) (t : Target) (h : lower s = t) : Sound s t := by
  subst t
  intro e
  cases s with
  | literal => simp only [source,target,lower,ThorExpr.ordered,dedup]
  | member v k neg => cases neg <;> simp [source,target,lower]
  | count | delete => rfl

end ThorSets
