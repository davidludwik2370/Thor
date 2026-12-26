import P3GeneralFormation

/- Rules on already converted operands. The comparison dictionary
   describes ordinary comparisons at the resolved operand type. In
   particular, greater and greater-or-equal are not negations of less
   and less-or-equal when that type has unordered values. -/
namespace Production.Standard.General.Choice
open PartC Control
set_option autoImplicit false
variable {α : Type} {p : Project α}

inductive Relation where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq

structure Domain (α : Type) where
  test : Relation → α → α → Bool
  bit : Bool → α
  read : List α → Bool
  boolean : ∀ b, read [bit b] = b

def logic (d : Domain α) (conjunction : Bool) (x y : Term α) :=
  branch d.read x (if conjunction then y else values [d.bit true])
    (if conjunction then values [d.bit false] else y)

theorem short (d : Domain α) (andOp : Bool) {a h n xs k j}
    (head : Runs p a h n xs (.normal [d.bit (!andOp)]) k j) (rhs : Term α) :
    Runs p (logic d andOp a rhs) h n xs (.normal [d.bit (!andOp)]) k j := by
  have resume : Runs p (if d.read [d.bit (!andOp)] then
      (if andOp then rhs else values [d.bit true]) else
      (if andOp then values [d.bit false] else rhs))
      k j [] (.normal [d.bit (!andOp)]) k j := by
    rw [d.boolean]
    cases andOp <;> exact finish _ _ _
  simpa [logic] using selected (truth := d.read) head resume

def between (d : Domain α) (closed : Bool) (value low high : α) :=
  d.test .le low value && d.test (if closed then .le else .lt) value high

def bad {α : Type} : Term α := Resolved.malformed "invalid operand pack"
def interval (d : Domain α) (closed negate : Bool) (x lo hi : Term α) : Term α :=
  collect [x,lo,hi] fun
    | [[v],[a],[b]] => values [d.bit (between d closed v a b != negate)]
    | _ => bad

theorem endpoints {x lo hi h n xs v a b k j}
    (args : Arguments p [x,lo,hi] h n xs [[v],[a],[b]] k j) (d : Domain α) (closed neg) :
    Runs p (interval d closed neg x lo hi) h n xs
      (.normal [d.bit (between d closed v a b != neg)]) k j := by
  unfold interval
  rw [← List.append_nil xs]
  apply args.thenRun
  exact finish _ _ _

inductive Pattern (α : Type) where
  | condition (test : Term α)
  | exactValue (literal : α)
  | span (closed : Bool) (low high : α)
  | dynamic (op : Relation) (other : Term α)
  | bounds (closed : Bool) (low high : Term α)

-- Only ordinary constant cases and constant ranges provide explicit
-- coverage. Relational prefixes never fill an enum coverage obligation.
def covers (d : Domain α) (v : α) : Pattern α → Bool
  | .exactValue a => d.test .eq v a
  | .span closed a b => between d closed v a b
  | _ => false

def explicit : Pattern α → Bool
  | .condition _ => false
  | _ => true

def matchesOne (d : Domain α) (v : α) : Pattern α → Term α
  | .condition test => test
  | .dynamic op rhs => .bind rhs fun
    | [other] => values [d.bit (d.test op v other)]
    | _ => bad
  | .bounds closed low high => interval d closed false (values [v]) low high
  | pat => values [d.bit (covers d v pat)]

def anyOf (d : Domain α) (v : α) : List (Pattern α) → Term α
  | [] => values [d.bit false]
  | x::xs => logic d false (matchesOne d v x) (anyOf d v xs)

-- Patterns for a row are nonempty except at the default. The native
-- type judgment still checks ordinary duplicate cases and overlapping
-- constant ranges. This test specifies the additional Thor requirements.
abbrev Row (α β : Type) := List (Pattern α) × β
variable {β : Type}
def admissible (d : Domain α) (hasValue needResult compileTime partialEnum : Bool)
    (members : Option (List α)) (rows : List (Row α β)) : Bool :=
  let cases := rows.flatMap Prod.fst
  let defaults := (rows.filter fun r => r.1.isEmpty).length
  let exhaustive := match members with
    | some vs => !partialEnum && vs.all fun x => cases.any (covers d x)
    | none => false
  defaults ≤ 1 && cases.all (fun pat => explicit pat == hasValue) &&
    (members.isNone || partialEnum || exhaustive) &&
    (!needResult || defaults == 1 || (!compileTime && exhaustive))

theorem requiredDefault (d : Domain α) (rows : List (Row α β)) (hasValue ct part)
    (ok : admissible d hasValue true ct part none rows) :
    (rows.filter fun r => r.1.isEmpty).length = 1 := by
  simp [admissible] at ok
  exact ok.2

def dispatch (d : Domain α) (site : Site) (subject : Option (Term α))
    (rows : List (Row α β)) (body : β → Term α) (absent : Term α) : Term α :=
  .bind (subject.getD (values [d.bit true])) fun
  | [v] => labelled site (search site d.read (rows.map fun r =>
      ⟨if r.1.isEmpty then none else some (anyOf d v r.1),body r.2⟩) absent)
  | _ => bad

inductive Result (α : Type) where
  | yield (args : List (Term α))
  | nonreturning (expr : Term α)
  | keep

def deliver (store : Option (List α → Term α)) : Result α → Term α
  | .yield args => .bind (Control.ordered args) (store.getD values)
  | .nonreturning e => .bind e fun _ => Resolved.malformed "nonreturning arm returned"
  | .keep => if store.isSome then skip else Resolved.malformed "break without assignment"

def choose (d : Domain α) (site : Site) (subject : Option (Term α))
    (rows : List (Row α (Result α))) (store : Option (List α → Term α)) :=
  dispatch d site subject rows (deliver store) (trap site "unmatched enum value")

def writeChoice (d : Domain α) (site : Site) (subject : Option (Term α))
    (rows : List (Row α (Result α))) (lhs : List (Term α)) (write : α → α → Term α) : Term α :=
  .bind (Control.ordered lhs) fun dst => choose d site subject rows (some (commit write dst))

theorem addresses {h n lhs xs places k j ys r t l} (d : Domain α) (site subject rows write)
    (left : Arguments p lhs h n xs places k j)
    (right : Runs p (choose d site subject rows (some (commit write places.flatten)))
      k j ys r t l) :
    Runs p (writeChoice d site subject rows lhs write) h n (xs ++ ys) r t l :=
  bind left.done right

theorem noStore (store : List α → Term α) (h n) :
    Runs p (deliver (some store) .keep) h n [] (.normal []) h n := finish _ _ _

-- Expected result types are supplied at the use. No-return arms and
-- assignment skips carry no witness for inference. A normal void arm
-- cannot be confused with either. The parser distinguishes a bare skip
-- from a nested break, and supplies no fallthrough result constructor.
inductive Contribution (β : Type) where
  | outputs (types : List β)
  | never
  | skipWrite
  deriving DecidableEq

def resultTypes [DecidableEq β] (wholeAssignment : Bool) (expected : Option (List β))
    (arms : List (Contribution β)) : Option (List β) := do
  let ts ← expected.orElse (fun _ => arms.findSome? fun
    | .outputs xs => some xs
    | _ => none)
  guard (!ts.isEmpty && arms.all fun
    | .outputs xs => decide (ts = xs)
    | .skipWrite => wholeAssignment
    | .never => true)
  return ts

theorem noWitness [DecidableEq β] (n : Nat) (whole : Bool) :
    resultTypes (β := β) whole none (List.replicate n .never) = none := by
  have h : (List.replicate n (Contribution.never (β := β))).findSome?
      (fun | .outputs xs => some xs | _ => none) = none := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ]
  simp [resultTypes,h]

end Production.Standard.General.Choice
