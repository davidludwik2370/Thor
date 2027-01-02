import HLinked

namespace Practical.Hardening.Control
open Practical.Hardening
open Practical.Hardening.Execution (Op)
open Practical.Hardening.Storage (Action)
open Practical.Hardening.Summary (Slots)
set_option autoImplicit false

-- Only stable facts use a key. Each dynamic choice is independent. Tests
-- with effects execute those effects before entering the choice.
inductive Guard where
  | fixed (value : Bool)
  | input (key : Nat) (polarity : Bool)
  | dynamic

inductive Signal where
  | next
  | ret (output : Slots)
  | stop
  | leave (label : Nat)
  | again (label : Nat)
  | fall

-- A switch uses ordered choices and arm boundaries. Fallthrough enters
-- the following arm without re-testing its guard. A loop test is a choice
-- at the head of the body with leave on its false edge.
inductive Code where
  | act (op : Op)
  | later (cleanup : Action)
  | jump (how : Signal)
  | seq (first rest : Code)
  | choose (guard : Guard) (yes no : Code)
  | block (body : Code)
  | label (key : Nat) (body : Code)
  | loop (key : Nat) (body post : Code)
  | arm (body following : Code)

inductive Frame where
  | todo (code : Code)
  | close (outer : List Action)
  | catchBreak (key : Nat)
  | back (key : Nat) (body post : Code)
  | fallInto (following : Code)

structure State where
  todo : List Frame
  signal : Signal := .next
  ops : List Op := []
  pending : List Action := []

def beginAt (c : Code) : State := {todo := [.todo c]}

-- A scalar/void fallthrough has no owner positions. A value-producing
-- implicit return is a ret, just like an explicit one.
inductive Outcome where
  | normal (ops : List Op) (pending : List Action) (output : Slots)
  | stopped (ops : List Op)
  | invalid

inductive Turn where
  | done (out : Outcome)
  | go (next : State)
  | fork (guard : Guard) (yes no : State)

def enter (s : State) (c : Code) : Turn :=
  let push := fun k => {s with todo := Frame.todo k :: s.todo}
  match c with
  | .act a => .go {s with ops := s.ops ++ [a]}
  | .later a => .go {s with pending := s.pending ++ [a]}
  | .jump how => .go {s with signal := how}
  | .seq a b => .go {s with todo := .todo a :: .todo b :: s.todo}
  | .choose g a b => .fork g (push a) (push b)
  | .block a => .go {s with todo := .todo a :: .close s.pending :: s.todo, pending := []}
  | .label k a => .go {s with todo := .todo a :: .catchBreak k :: s.todo}
  | .loop k b post => .go {s with todo := .todo b :: .back k b post :: s.todo}
  | .arm a b => .go {s with todo := .todo a :: .fallInto b :: s.todo}

def unwind (s : State) (outer : List Action) : State :=
  {s with ops := s.ops ++ s.pending.reverse.map Op.use, pending := outer}

-- A return snapshots the result before *any* remaining cleanup. Carry
-- those registrations into Returns.saved / unwound in registration order.
def resume (s : State) : Frame → Turn
  | .todo code => match s.signal with
    | .next => enter s code
    | _ => .go s
  | .close outer => match s.signal with
    | .ret _ => .go {s with pending := outer ++ s.pending}
    | .stop => .done (.stopped s.ops)
    | _ => .go (unwind s outer)
  | .catchBreak k => match s.signal with
    | .leave j => .go (if j = k then {s with signal := .next} else s)
    | _ => .go s
  | .back k b post =>
    let repeatAt := {s with todo := .todo post :: .todo (.loop k b post) :: s.todo, signal := .next}
    match s.signal with
    | .next => .go repeatAt
    | .again j => .go (if j = k then repeatAt else s)
    | .leave j => .go (if j = k then {s with signal := .next} else s)
    | _ => .go s
  | .fallInto b => match s.signal with
    | .fall => .go {s with signal := .next, todo := .todo b :: s.todo}
    | _ => .go s

def turn (s : State) : Turn :=
  match s.signal, s.todo with
  | .stop, _ => .done (.stopped s.ops)
  | _, f::fs => resume {s with todo := fs} f
  | .next, [] => .done (.normal s.ops s.pending [])
  | .ret out, [] => .done (.normal s.ops s.pending out)
  | _, [] => .done .invalid

theorem returnOrder (s : State) (outer : List Action) (xs : Slots) (h : s.signal = .ret xs) :
    resume s (.close outer) = .go {s with pending := outer ++ s.pending} ∧
    (outer ++ s.pending).reverse = s.pending.reverse ++ outer.reverse := by simp [resume,h]

theorem ordinaryOrder (s : State) (outer : List Action)
    (h : s.signal = .next ∨ (∃ j, s.signal = .leave j ∨ s.signal = .again j) ∨ s.signal = .fall) :
    resume s (.close outer) = .go (unwind s outer) := by
  rcases h with h | ⟨_,h|h⟩ | h <;> simp [resume,h]

theorem noSuffix (s : State) (c : Code) (h : s.signal ≠ .next) :
    resume s (.todo c) = .go s := by
  cases eq : s.signal <;> simp_all [resume]

theorem stopped (s : State) (h : s.signal = .stop) :
    turn s = .done (.stopped s.ops) := by simp [turn,h]

-- Concrete runs fix one valuation of immutable input predicates for the
-- entire execution. Dynamic predicates may change on each visit.
abbrev Env := Nat → Bool
def permits (env : Env) : Guard → Bool → Prop
  | .fixed x, b => b = x
  | .input k p, b => b = (env k == p)
  | .dynamic, _ => True

def Step (env : Env) (s t : State) :=
  match turn s with
  | .done _ => False
  | .go u => t = u
  | .fork g a b => (permits env g true ∧ t = a) ∨ (permits env g false ∧ t = b)

inductive Finishes (env : Env) : State → Outcome → Prop where
  | endAt {s o} : turn s = .done o → Finishes env s o
  | more {s t o} : Step env s t → Finishes env t o → Finishes env s o

-- A depth cut is an actual execution prefix with a step still possible.
def Beyond (env : Env) : Nat → State → Prop
  | 0, s => ∃ t, Step env s t
  | n+1, s => ∃ t, Step env s t ∧ Beyond env n t

-- Read registrations directly from the stack, from the innermost scope
-- outwards, independently of how many continuations a return crosses.
def onReturn : List Frame → List Action
  | [] => []
  | .close xs :: tail => xs.reverse ++ onReturn tail
  | _ :: tail => onReturn tail

theorem goIff {env s t o} (h : turn s = .go t) :
    Finishes env s o ↔ Finishes env t o := by
  constructor
  · intro run
    cases run with
    | endAt eq => simp [h] at eq
    | more step suffix =>
      simp only [Step,h] at step
      subst_vars
      exact suffix
  · exact fun suffix => .more (by simp [Step,h]) suffix

theorem returnSnapshot (env : Env) (ops : List Op) (pending : List Action)
    (out : Slots) (stack : List Frame) (o : Outcome) :
    Finishes env ⟨stack,.ret out,ops,pending⟩ o ↔
      o = .normal ops ((onReturn stack).reverse ++ pending) out := by
  induction stack generalizing pending with
  | nil =>
    constructor
    · intro run
      cases run with
      | endAt eq => exact (Turn.done.inj eq).symm
      | more step _ => contradiction
    · rintro rfl
      exact .endAt rfl
  | cons f fs ih =>
    cases f with
    | close outer =>
      rw [goIff (t := ⟨fs,.ret out,ops,outer ++ pending⟩) (by rfl), ih]
      simp [onReturn]
    | _ =>
      rw [goIff (t := ⟨fs,.ret out,ops,pending⟩) (by rfl), ih]
      rfl

end Practical.Hardening.Control
