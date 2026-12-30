/- The control language operates on resolved actions. An action cannot
   jump out of a defer. Failure and traps remain possible during cleanup.
   A loop iteration has its own lexical stack, including on continue. -/
namespace Practical.Cleanup.Order
set_option autoImplicit false

inductive Signal where
  | next
  | returning
  | stop (label : Nat)
  | again (label : Nat)
  deriving DecidableEq

inductive Code (α : Type) where
  | skip
  | action (a : α)
  | register (a : α)
  | thenDo (first rest : Code α)
  | choose (yes no : Code α)
  | flag (slot : Nat) (want : Bool) (yes no : Code α)
  | scope (body : Code α)
  | switch (label : Nat) (body : Code α)
  | loop (label : Nat) (body post : Code α)
  | jump (sig : Signal)
  | trap

inductive Target (α : Type) where
  | inner
  | switch (label : Nat)
  | loop (label : Nat) (restart : List (Code α))

structure Frame (α : Type) where
  target : Target α
  rest : List (Code α)
  pending : List α

abbrev Stack (α : Type) := List (Frame α)
inductive Cursor (α : Type) where
  | run (todo : List (Code α)) (pending : List α) (outer : Stack α)
  | drain (signal : Signal) (pending : List α) (outer : Stack α)

inductive Edge (α : Type) where
  | advance (pc : Cursor α)
  | perform (a : α) (pc : Cursor α)
  | finish (s : Signal)
  | trap
  | invalid

variable {α : Type}

def resume (why : Signal) : Stack α → Edge α
  | [] => match why with
    | .next | .returning => .finish why
    | _ => .invalid
  | ⟨t,rest,pending⟩::outer =>
    let leave := Edge.advance (.run rest pending outer)
    let bypass := Edge.advance (.drain why pending outer)
    match why,t with
    | .next, .loop _ again => .advance (.run (again ++ rest) pending outer)
    | .next,_ => leave
    | .stop i,.loop j _ | .stop i,.switch j => if i == j then leave else bypass
    | .again i,.loop j again =>
      if i == j then .advance (.run (again ++ rest) pending outer) else bypass
    | _,_ => bypass

def next (capture : α → Option α) (test : Nat → Option Bool) (pick : Bool) : Cursor α → Edge α
  | .drain why [] stack => resume why stack
  | .drain why (a::more) stack => .perform a (.drain why more stack)
  | .run [] pending stack => .advance (.drain .next pending stack)
  | .run (c::rest) pending stack =>
    let enter := fun t body => Edge.advance (.run [body] [] (⟨t,rest,pending⟩::stack))
    let go := fun body => Edge.advance (.run (body::rest) pending stack)
    match c with
    | .skip => .advance (.run rest pending stack)
    | .action a => .perform a (.run rest pending stack)
    | .register a => match capture a with
      | some saved => .advance (.run rest (saved::pending) stack)
      | none => .invalid
    | .thenDo a b => .advance (.run (a::b::rest) pending stack)
    | .choose a b => go (if pick then a else b)
    | .flag i want a b => match test i with
      | none => .invalid
      | some v => go (if v == want then a else b)
    | .scope a => enter .inner a
    | .switch l a => enter (.switch l) a
    | .loop l a post => enter (.loop l [post,.loop l a post]) a
    | .jump why => .advance (.drain why pending stack)
    | .trap => .trap

-- These are consecutive control edges. If an action fails it need not
-- have a continuation. No action before the failure can be skipped.
inductive Issues (capture : α → Option α) (test : Nat → Option Bool) : Cursor α → List α → Cursor α → Prop where
  | nil (c) : Issues capture test c [] c
  | perform {c a k more last} (edge : ∀ b, next capture test b c = .perform a k)
      (tail : Issues capture test k more last) : Issues capture test c (a::more) last

variable (capture : α → Option α)

theorem lifo (t : Nat → Option Bool) (sig : Signal) (pending earlier : List α)
    (outer : Stack α) :
    Issues capture t (.drain sig (pending ++ earlier) outer) pending (.drain sig earlier outer) := by
  induction pending with
  | nil => exact .nil _
  | cons a xs ih => exact .perform (fun _ => rfl) ih

theorem order (t : Nat → Option Bool) (sig : Signal) (reached earlier : List α)
    (outer : Stack α) :
    Issues capture t (.drain sig (reached.foldl (fun xs a => a::xs) earlier) outer)
      reached.reverse (.drain sig earlier outer) := by
  have aux : ∀ (ys : List α), reached.foldl (fun xs a => a::xs) ys = reached.reverse ++ ys := by
    induction reached with
    | nil => simp
    | cons a xs ih => intro ys; simp [ih]
  rw [aux]; exact lifo ..

theorem registered (t b) (a saved : α) (ok : capture a = some saved) rest pending stack :
    next capture t b (.run (.register a::rest) pending stack) =
      .advance (.run rest (saved::pending) stack) := by simp [next,ok]

theorem selected (t b) (x y : Code α) rest pending stack :
    next capture t b (.run (.choose x y::rest) pending stack) =
      .advance (.run ((if b then x else y)::rest) pending stack) := rfl

theorem jump (t b why) (rest : List (Code α)) pending stack :
    next capture t b (.run (.jump why::rest) pending stack) =
      .advance (.drain why pending stack) := rfl

theorem iteration (t b l) (body post : Code α) rest pending stack :
    next capture t b (.run (.loop l body post::rest) pending stack) =
      .advance (.run [body] [] (⟨.loop l [post,.loop l body post],rest,pending⟩::stack)) ∧
    ∀ why, why = Signal.next ∨ why = .again l →
      next capture t b (.drain why [] (⟨.loop l [post,.loop l body post],rest,pending⟩::stack)) =
        .advance (.run (post::.loop l body post::rest) pending stack) := by
  refine ⟨rfl,?_⟩
  rintro why (rfl|rfl) <;> simp [next,resume]

theorem switchExit (l i) (rest : List (Code α)) pending stack :
    resume (.stop i) (⟨.switch l,rest,pending⟩::stack) =
      (if i = l then .advance (.run rest pending stack) else
        .advance (.drain (.stop i) pending stack)) := by simp [resume]

theorem leave (f : Frame α) stack :
    resume .returning (f::stack) = .advance (.drain .returning f.pending stack) := by
  cases f with | mk t _ _ => cases t <;> rfl

end Practical.Cleanup.Order
