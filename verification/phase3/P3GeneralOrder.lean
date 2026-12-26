import P3GeneralExecution

namespace Production.Standard.General.Control
open PartC
set_option autoImplicit false

variable {α : Type} {p : Project α}

-- Keep the partitions until the caller decides whether to expand a
-- result list. Even an expression with no results can have effects.
def collect : List (Term α) → (List (List α) → Term α) → Term α
  | [],k => k []
  | a::tail,k => .bind a fun vs => collect tail (fun more => k (vs::more))

def ordered (args : List (Term α)) := collect args (fun groups => values groups.flatten)

inductive Arguments (p : Project α) :
    List (Term α) → Heap → Nat → List Effect → List (List α) → Heap → Nat → Prop where
  | empty (h n) : Arguments p [] h n [] [] h n
  | next {a tail h n left xs k j right ys t l}
      (one : Runs p a h n left (.normal xs) k j)
      (rest : Arguments p tail k j right ys t l) :
      Arguments p (a::tail) h n (left ++ right) (xs::ys) t l

theorem Arguments.thenRun {cs h n trace groups k j}
    (args : Arguments p cs h n trace groups k j)
    {f : List (List α) → Term α} {es r t l}
    (last : Runs p (f groups) k j es r t l) :
    Runs p (collect cs f) h n (trace ++ es) r t l := by
  induction args generalizing f with
  | empty => exact last
  | @next a tail h n left xs k j right ys t l one rest ih =>
    rw [List.append_assoc]
    exact bind one (ih (f := fun more => f (xs::more)) last)

theorem Arguments.done {cs h n trace groups k j}
    (args : Arguments p cs h n trace groups k j) :
    Runs p (ordered cs) h n trace (.normal groups.flatten) k j := by
  simpa [ordered] using args.thenRun (f := fun more => values more.flatten)
    (finish (.normal _) k j)

theorem Arguments.interrupted {cs h n trace groups k j} (args : Arguments p cs h n trace groups k j)
    {a es r t l} (out : Runs p a k j es r t l) (skipRest : ∀ vs, r ≠ .normal vs)
    (tail : List (Term α)) (f : List (List α) → Term α) :
    Runs p (collect (cs ++ a::tail) f) h n (trace ++ es) r t l := by
  induction args generalizing f with
  | empty => exact escape out skipRest _
  | next one _ ih =>
    rw [List.append_assoc]
    exact bind one (ih out _)

def invokeAt (key : Callee) (site : Site) (args : List (Term α)) :=
  Term.bind (ordered args) (fun vs => Term.call key site vs)

-- Reading the callback happens before reading the actuals. Invocation
-- itself, including the nullable target check, happens after the actuals.
def indirect (checked : Bool) (resolve : List α → Option Callee) (target : Term α)
    (site : Site) (args : List (Term α)) : Term α :=
  .bind target fun got =>
    let f := resolve got
    .bind (ordered args) fun vs => match f with
      | none => if checked then trap site "Cannot call a nil fn callback"
          else .action (.indirect site none skip)
      | some key => .action (.indirect site key.1 (.call key site vs))

theorem application {cs h n trace groups k j key body site es pos vs t l}
    (args : Arguments p cs h n trace groups k j) (found : p.table key = some body)
    (callee : Runs p (body site groups.flatten j) k (j+1) es (.ret pos vs) t l) :
    Runs p (invokeAt key site cs) h n (trace ++ es) (.normal vs) t l :=
  bind args.done (invoke found callee)

def branch (truth : List α → Bool) (test yes no : Term α) : Term α :=
  .bind test fun vs => if truth vs then yes else no

theorem selected {test yes no h n xs vs k j ys r t l} {truth : List α → Bool}
    (guarded : Runs p test h n xs (.normal vs) k j)
    (arm : Runs p (if truth vs then yes else no) k j ys r t l) :
    Runs p (branch truth test yes no) h n (xs ++ ys) r t l := bind guarded arm

-- A declaration's initializer is evaluated *outside* the scope of
-- the new binding. Registration in the continuation captures locations.
def declare (init : Term α) (next : List α → Nat → Term α) : Term α :=
  .bind init fun vs => .fresh (next vs)

theorem declared {init h n xs vs k j ys r t l} {next : List α → Nat → Term α}
    (before : Runs p init h n xs (.normal vs) k j)
    (after : Runs p (next vs j) k (j+1) ys r t l) :
    Runs p (declare init next) h n (xs ++ ys) r t l := bind before (activation after)

-- LHS addresses first, then RHS values, then writes. Never truncate
-- unlike-length lists. Tuple expansion and blanks belong to the statically
-- selected destination convention.
def commit (write : α → α → Term α) (xs ys : List α) : Term α :=
  if xs.length = ys.length then
    (xs.zip ys).foldr (fun pair tail => sequence (write pair.1 pair.2) tail) skip
  else .action (.stop (.failed "assignment arity"))

def assign (write : α → α → Term α) (lhs rhs : List (Term α)) : Term α :=
  .bind (ordered lhs) fun dst => .bind (ordered rhs) fun vs => commit write dst vs

theorem assigned {lhs rhs h n xs dst k j ys source u i effects r t l}
    {write : α → α → Term α}
    (places : Arguments p lhs h n xs dst k j)
    (operands : Arguments p rhs k j ys source u i)
    (writes : Runs p (commit write dst.flatten source.flatten) u i effects r t l) :
    Runs p (assign write lhs rhs) h n (xs ++ (ys ++ effects)) r t l :=
  bind places.done (bind operands.done writes)

end Production.Standard.General.Control
