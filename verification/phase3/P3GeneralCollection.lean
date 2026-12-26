import P3GeneralChoice
import P3ArithmeticProofs

namespace Production.Standard.General.Collection
open PartC Control
set_option autoImplicit false

-- First type each element under its selected expectation, before any
-- execution. A contextual element type overrides ordinary defaulting.
-- The operand facts are the native literal-default and assignment
-- judgments, with no access to the enclosing expression.
structure Element where
  defaulted : Option Ground
  fits : Ground → Prop

def element (context : Option Ground) (xs : List Element) :=
  context.orElse fun _ => xs.head?.bind Element.defaulted

def ArrayLiteral (context : Option Ground) (xs : List Element) (ty : Ground) :=
  ∃ e, element context xs = some e ∧ ty = .fixed xs.length e ∧ ∀ x ∈ xs, x.fits e

theorem empty (context ty) :
    ArrayLiteral context [] ty ↔ ∃ e, context = some e ∧ ty = .fixed 0 e := by
  simp [ArrayLiteral,element]

theorem fixed {context xs ty} (yes : ArrayLiteral context xs ty) {other}
    (also : ArrayLiteral context xs other) : ty = other := by
  obtain ⟨a,ea,rfl,_⟩ := yes
  obtain ⟨b,eb,rfl,_⟩ := also
  rw [Option.some.inj (ea.symm.trans eb)]

variable {α β : Type} {p : Project α}

-- Constant values carry ordinary type identities through concatenation.
-- A slice's identity may itself be a declared type. No fresh heap
-- owner is introduced by either of these constant-only operations.
inductive Kind (β : Type) where
  | array (element : β)
  | slice (identity element : β)
  deriving DecidableEq

structure Literal (β α : Type) where
  kind : Kind β
  items : List α
  deriving DecidableEq

def concatenate [DecidableEq β] (x y : Option (Literal β α)) : Option (Literal β α) := do
  let a ← x
  let b ← y
  guard (a.kind = b.kind)
  return ⟨a.kind,a.items ++ b.items⟩

theorem shallow [DecidableEq β] (a b c : Literal β α) :
    concatenate (some a) (some b) = some c ↔
      a.kind = b.kind ∧ c.kind = a.kind ∧ c.items = a.items ++ b.items := by
  cases c
  by_cases eq : a.kind = b.kind <;> simp [concatenate,guard,eq,eq_comm,show (failure : Option Unit) = none from rfl]

def repeatBytes (bytes : Option (List UInt8)) (count : Option Int) : Option (List UInt8) := do
  let x ← bytes
  let n ← count
  guard (n ≥ 0)
  return (List.replicate n.toNat x).flatten

theorem exactLength {x n r} (ok : repeatBytes (some x) (some n) = some r) :
    n ≥ 0 ∧ r.length = n.toNat * x.length := by
  by_cases sign : 0 ≤ n
  case neg => simp [repeatBytes,guard,sign,show (failure : Option Unit) = none from rfl] at ok
  simp [repeatBytes,guard,sign] at ok
  subst r
  refine ⟨sign,?_⟩
  generalize n.toNat = k
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

-- Constant-only constraints see only the already resolved type or
-- constant identities. An unavailable operand cannot turn a negative
-- constraint into a satisfied one.
def constraint [DecidableEq β] (neg : Bool) (needle : Option β)
    (xs : List (Option β)) : Option Bool := do
  let key ← needle
  let entries ← xs.mapM id
  return decide (key ∈ entries) != neg

theorem constraintHit [DecidableEq β] (key : β) (xs : List β) (neg) :
    constraint neg (some key) (xs.map some) = some (decide (key ∈ xs) != neg) := by
  have all : (xs.map some).mapM (m := Option) id = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons,ih]
  simp [constraint,all]

-- A literal is fully built before searching. A preexisting view has a
-- different rule. Read one cell per comparison and stop on the first
-- match. Each cell read is an ordinary operation on the current heap.
def literal (pack : List α → α) (items : List (Term α)) : Term α :=
  .bind (Control.ordered items) fun vs => values [pack vs]

def member (needle container : Term α) (lookup : α → α → Term α) : Term α :=
  collect [needle,container] fun
    | [[x],[c]] => lookup x c
    | _ => Choice.bad

def scan (d : Choice.Domain α) (neg : Bool) (x : α) : List (Term α) → Term α
  | [] => values [d.bit neg]
  | get::xs => .bind get fun
    | [a] => if d.test .eq x a then values [d.bit (!neg)] else scan d neg x xs
    | _ => Choice.bad

theorem orderedLookup {needle container h n xs x c k j ys r t l}
    (lookup : α → α → Term α)
    (pair : Arguments p [needle,container] h n xs [[x],[c]] k j)
    (after : Runs p (lookup x c) k j ys r t l) :
    Runs p (member needle container lookup) h n (xs ++ ys) r t l := by
  unfold member
  apply pair.thenRun
  exact after

theorem found {d : Choice.Domain α} {x get h n xs a k j}
    (cell : Runs p get h n xs (.normal [a]) k j)
    (hit : d.test .eq x a) (neg tail) :
    Runs p (scan d neg x (get::tail)) h n xs (.normal [d.bit (!neg)]) k j := by
  rw [scan,← List.append_nil xs]
  apply bind cell
  simp [hit]
  exact finish _ _ _

def reduce (join : α → α → α) (zero : α) (d : Choice.Domain α) (optional : Bool)
    (args : List (Term α)) : Term α :=
  .bind (Control.ordered args) fun
    | [] => if optional then values [zero,d.bit false] else Choice.bad
    | a::as => values (as.foldl join a :: if optional then [d.bit true] else [])

theorem reduced {args h n xs parts k j a as}
    (all : Arguments p args h n xs parts k j) (first : parts.flatten = a::as)
    (join zero d opt) :
    Runs p (reduce join zero d opt args) h n xs
      (.normal (as.foldl join a :: if opt then [d.bit true] else [])) k j := by
  rw [← List.append_nil xs]
  apply bind all.done
  rw [first]
  exact finish _ _ _

end Production.Standard.General.Collection
