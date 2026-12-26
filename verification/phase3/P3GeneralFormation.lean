import P3GeneralClosure

/- A compositional type and arity judgment on *resolved* terms. All
   retained branches are checked. Failure to derive a shape is not a
   source rejection. An explicit, independently located cause is needed
   for that. This judgment does not discharge provenance or lifetimes. -/
namespace Production.Standard.General.Resolved.Formation
open PartC
set_option autoImplicit false

inductive Kind (β : Type) where
  | value (ty : β)
  | cell (ty : β)
  | blank
  deriving DecidableEq

-- A branch that cannot continue cannot constrain the type of an
-- alternative which does. A normal empty list is different from exit.
inductive Shape (β : Type) where
  | normal (outputs : List (Kind β))
  | exits
  deriving DecidableEq

variable {α op β : Type} [DecidableEq β]

def merge : Shape β → Shape β → Option (Shape β)
  | .exits,x | x,.exits => some x
  | .normal xs,.normal ys => if xs = ys then some (.normal xs) else none

theorem matching (xs ys : List (Kind β)) :
    (merge (.normal xs) (.normal ys)).isSome ↔ xs = ys := by
  by_cases ok : xs = ys <;> simp [merge,ok]

def fits : Kind β → Kind β → Bool
  | .cell x,.value y => decide (x = y)
  | .blank,.value _ => true
  | _,_ => false

def matchesAll : List (Kind β) → List (Kind β) → Bool
  | [],[] => true
  | d::ds,v::vs => fits d v && matchesAll ds vs
  | _,_ => false

theorem arity {ds vs : List (Kind β)} (h : matchesAll ds vs) :
    ds.length = vs.length := by
  induction ds generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons d ds ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp [matchesAll] at h
      exact congrArg Nat.succ (ih h.2)

structure Schema (α op β : Type) where
  boolean : β
  index : β
  collection : Calls.Gather.Shape → β → Option β
  literal : α → Option (Kind β)
  primitive : op → List (Kind β) → Option (List (Kind β))
  direct : Callee → Option (Signature β)
  callback : β → Option (Signature β)

structure Context (β : Type) where
  names : List (Callee × Kind β)
  results : List (Kind β)
  breaks : List Site := []
  continues : List Site := []
  falls : List Site := []
  -- Lexical permission, independent of whether a sibling can complete.
  -- Every procedure, including a called procedure, starts outside defer.
  inDefer : Bool := false

def valueTypes (ts : List β) : List (Kind β) := ts.map Kind.value

def call (s : Signature β) (vs : List (Kind β)) : Option (Shape β) :=
  if vs = valueTypes (s.arguments.map Parameter.type) then
    some (.normal (valueTypes s.results))
  else none

theorem exactArguments {s : Signature β} {args out}
    (ok : call s args = some out) :
    args = valueTypes (s.arguments.map Parameter.type) ∧ out = .normal (valueTypes s.results) := by
  unfold call at ok
  split at ok
  · exact ⟨by assumption,(Option.some.inj ok).symm⟩
  · contradiction

def void : Shape β → Bool
  | .normal [] | .exits => true
  | _ => false

def bool (s : Schema α op β) (v : Shape β) :=
  decide (v = .normal [.value s.boolean])

mutual
def infer (s : Schema α op β) (c : Context β) : Tree α op → Option (Shape β)
  | .literal v => (s.literal v).map (fun t => .normal [t])
  | .name key => (c.names.lookup key).map (fun t => .normal [t])
  | .list args => (pack s c args).map .normal
  | .primitive _ op args => do
    return .normal (← s.primitive op (← pack s c args))
  | .gather _ dest cursor lo hi _ row => do
    let k := Kind.value s.index
    guard ((← infer s c lo) = .normal [k])
    guard ((← infer s c hi) = .normal [k])
    let .normal [b,.value t] ← infer s {c with names := (cursor,k)::c.names} row | none
    guard (b = .value s.boolean)
    return .normal [.value (← s.collection dest t)]
  | .direct _ key args => do call (← s.direct key) (← pack s c args)
  | .callback _ _ target args => do
    let .normal [.value f] ← infer s c target | none
    call (← s.callback f) (← pack s c args)
  | .assign _ lhs rhs => do
    guard (matchesAll (← pack s c lhs) (← pack s c rhs))
    return .normal []
  | .thenDo x y => do
    let before ← infer s c x
    guard (void before)
    let after ← infer s c y
    return if before = .exits then .exits else after
  | .local keys init rest => do
    let .normal vs ← infer s c init | none
    guard (keys.length = vs.length ∧ keys.Nodup)
    infer s {c with names := keys.zip vs ++ c.names} rest
  | .ensure rest delayed => do
    let answer ← infer s c rest
    -- A trap may terminate cleanup. A return cannot escape from any
    -- retained child, even when merging with a normally completing arm.
    let inner := {c with breaks := [], continues := [], falls := [], inDefer := true}
    guard (void (← infer s inner delayed))
    return answer
  | .conditional test yes no => do
    guard (bool s (← infer s c test))
    merge (← infer s c yes) (← infer s c no)
  | .label name body => do
    guard (void (← infer s {c with breaks := name::c.breaks} body))
    return .normal []
  | .select _ arms absent => do
    let fallback ← infer s c absent
    -- No fallthrough in a value switch, even before the final arm.
    alternatives s {c with falls := []} none arms none fallback
  | .statementSwitch label arms => do
    let scope := {c with breaks := label::c.breaks, falls := []}
    guard (void (← alternatives s scope (some label) arms none (.normal [])))
    return .normal []
  | .trapAt .. => some .exits
  | .loop label test body post => do
    guard (bool s (← infer s c test))
    guard (void (← infer s {c with breaks := label::c.breaks,continues := label::c.continues} body))
    guard ((← infer s c post) = .normal [])
    return .normal []
  | .ret _ args => do
    guard (!c.inDefer)
    guard ((← pack s c args) = c.results)
    return .exits
  | .namedReturn _ lhs args => do
    guard (!c.inDefer)
    guard ((← pack s c args) = c.results)
    guard (matchesAll (← pack s c lhs) c.results)
    return .exits
  | .leave _ label => if label ∈ c.breaks then some .exits else none
  | .again _ label => if label ∈ c.continues then some .exits else none
  | .fall _ label => if label ∈ c.falls then some .exits else none
def pack (s : Schema α op β) (c : Context β) : List (Tree α op) → Option (List (Kind β))
  | [] => some []
  | a::tail => do
    let .normal first ← infer s c a | none
    return first ++ (← pack s c tail)
def alternatives (s : Schema α op β) (c : Context β) (label : Option Site) :
    List (Option (Tree α op) × Tree α op) → Option (Shape β) → Shape β → Option (Shape β)
  | [],seen,miss => pure (seen.getD miss)
  | (test,body)::tail,seen,miss => do
    if let some e := test then guard (bool s (← infer s c e))
    let arm ← infer s {c with falls := label.toList} body
    let all ← alternatives s c label tail (if test.isNone then some arm else seen) miss
    guard (!test.isNone || seen.isNone)
    merge arm all
end

end Production.Standard.General.Resolved.Formation
