import P3GeneralSpecOperators
import P3GeneralSpecBindings

namespace Production.Standard.General.Spec.NumericCopy
open PartC Control Source
set_option autoImplicit false

-- Provenance belongs to each result, not to the statement that ends
-- up consuming it. Parentheses, multiple results, switch and optional
-- selection forward the selected provenance. A load of a field or
-- subscript is a read, even when the enclosing value was temporary.
inductive Origin where
  | read | borrowed | constant | returnedSlot | fresh
  deriving DecidableEq

inductive Producer where
  | load (borrowed resultSlot : Bool)
  | literal | operation | call | property | reconstruction
  deriving DecidableEq

def origin (producer : Producer) (edge : Edge) : Origin :=
  if edge.role = .constant then .constant else
  match producer with
  | .load true _ => .borrowed
  | .load false true => .returnedSlot
  | .load .. => .read
  | _ => .fresh

-- Dispatch on the whole consumed value. A literal entry, individual
-- append, assignment or explicit return consumes a value directly.
-- A transfer of all elements by copy or spread consumes a container.
inductive Sink where
  | direct | bareReturn | observe | container | nativeCopy
  deriving DecidableEq

inductive Plan where
  | shallow | move | clone | snapshot | transient | borrow
  deriving DecidableEq

def plan (ty : Ground) (x : Origin) (to : Sink) : Option Plan := do
  if to == .nativeCopy || to == .container || (Raw.numberKind ty).isNone then
    return .shallow
  match to with
  | .bareReturn =>
    guard (x == .returnedSlot)
    return .move
  | .observe =>
    return match x with
    | .fresh => .transient
    | .constant => .borrow
    | _ => .snapshot
  | _ => return if x == .fresh then .move else .clone

def policy : Plan → Exact.Policy
  | .clone | .snapshot => .clone
  | .move | .transient => .move
  | .borrow | .shallow => .shallow

-- A snapshot denotes the observed mathematical value. An immutable
-- borrow is permitted when no intervening effect can change that
-- value or end its lifetime. A direct transfer creates an independent
-- owner even for a read from a mutable named result.
def delivers (t : Ground) (x : Origin) (to : Sink) (src dst : Exact.StoredNumber) :=
  ∃ action, plan t x to = some action ∧ Exact.copy (policy action) src dst ∧
    ((to ≠ .container ∧ to ≠ .nativeCopy) → Raw.numberKind t = some src.value.kind)

def deletable (t : Ground) (role : Wiring.Role) (x : Origin) :=
  (Raw.numberKind t).isSome ∧ (∃ a, role = .place a true) ∧
    (x = .read ∨ x = .returnedSlot)

variable {α : Type}
-- These are the same copy, allocation and release operations that
-- implement delivers. Snapshot and clone take the current allocator.
structure Storage (α : Type) where
  clone : α → Term α
  release : α → Term α

-- The lifetime of a non-retained operand ends at its consumer, even
-- if a later sibling takes a structured early exit. The hook is inside
-- the evaluated arm. A skipped arm has no cleanup registration.
def observing (s : Storage α) (t : Ground) (x : Origin) (value : α)
    (consume : α → Term α) : Term α :=
  let bracket := fun held => Term.ensure (consume held) (fun _ => s.release held)
  match plan t x .observe with
  | some .transient => bracket value
  | some .snapshot => .bind (s.clone value) fun
    | [held] => bracket held
    | _ => Choice.bad
  | some .shallow | some .borrow => consume value
  | _ => Choice.bad

-- A direct result has to survive the next operand. Prepare it at the
-- producer boundary, not after evaluating the complete list. Pending
-- owners unwind on a later early return. A completed pack passes all
-- its ownership onward, including through a simultaneous replacement.
def pending (s : Storage α) (t : Ground) (x : Origin) (value : α)
    (rest : Term α) : Term α :=
  let keep := fun held => Term.handle rest fun
    | .normal tail => values (held::tail)
    | exit => sequence (s.release held) (.finish exit)
  match plan t x .direct with
  | some .move => keep value
  | some .clone => .bind (s.clone value) fun
    | [held] => keep held
    | _ => Choice.bad
  | some .shallow => .bind rest fun tail => values (value::tail)
  | _ => Choice.bad

def prepared (s : Storage α) : List (Ground × Origin) → List α → Term α → Term α
  | [],[],rest => rest
  | (t,x)::ts,v::vs,rest => pending s t x v (prepared s ts vs rest)
  | _,_,_ => Choice.bad

-- retireOld addresses the captured locations. A repeated destination
-- replaces the preceding installed value, exactly as in ordinary
-- assignment. An entry owns its new contents only at the store.
def replace (s : Storage α) (destinations : List (Term α))
    (args : List (List (Ground × Origin) × Term α))
    (retireOld : α → Term α) (store : α → α → Term α) : Term α :=
  .bind (Control.ordered destinations) fun places =>
    let pack := args.foldr (fun (ts,op) rest =>
      Term.bind op fun vs => prepared s ts vs rest) skip
    .bind pack fun held =>
      commit (fun dst v => sequence (retireOld dst) (store dst v)) places held

end Production.Standard.General.Spec.NumericCopy
