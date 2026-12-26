/- Foreign interfaces are specifications. Validate the caller's evaluation
   trace and ownership evidence without assuming an implementation proof.
   Generations here are logical roots, not argument spellings. -/
namespace ThorForeign

inductive Mode where
  | value | borrow | retainStatic | consume
  deriving DecidableEq

inductive Evidence where
  | scalar | literal | viewOf (root : Nat) | owner (root : Nat)
  deriving DecidableEq

def root : Evidence → Option Nat
  | .viewOf n | .owner n => some n
  | _ => none

def valid (live : List Nat) : Mode → Evidence → Bool
  | .value, .scalar | .retainStatic, .literal | .borrow, .literal => true
  | .borrow, .viewOf n | .borrow, .owner n | .consume, .owner n => live.contains n
  | _, _ => false

-- The occurrence number tracks evaluation, separate from the value.
structure Arg where
  occurrence : Nat
  evidence : Evidence
  deriving DecidableEq

def validate (live : List Nat) : List Mode → List Arg → Bool
  | [], [] => true
  | m::ms, a::args => valid live m a.evidence && validate live ms args
  | _, _ => false

def takes (ms : List Mode) (as : List Arg) :=
  (ms.zip as).filterMap fun (m,a) => if m = .consume then root a.evidence else none

def accepts (live : List Nat) (ms : List Mode) (src actual : List Arg) : Bool :=
  decide (src = actual) && decide (src.map Arg.occurrence).Nodup && validate live ms actual &&
  (takes ms actual).all fun x =>
    ((actual.filterMap (fun a => root a.evidence)).count x == 1)

theorem arity (live : List Nat) (ms : List Mode) (args : List Arg)
    (h : validate live ms args) :
    ms.length = args.length ∧ ∀ pair ∈ ms.zip args, valid live pair.1 pair.2.evidence := by
  induction ms generalizing args with
  | nil => cases args <;> simp_all [validate]
  | cons m ms ih =>
    cases args with
    | nil => contradiction
    | cons a args =>
      obtain ⟨ha,tail⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨n,ok⟩ := ih args tail
      simp [n,ha]
      exact fun x y => ok (x,y)

def remaining (live : List Nat) (ms : List Mode) (args : List Arg) :=
  live.filter (fun n => !(takes ms args).contains n)

theorem checked (live ms src actual) (h : accepts live ms src actual) :
    actual = src ∧ (actual.map Arg.occurrence).Nodup ∧ ms.length = actual.length ∧
    (∀ pair ∈ ms.zip actual, valid live pair.1 pair.2.evidence) ∧
    ∀ x ∈ takes ms actual, x ∉ remaining live ms actual ∧
      (actual.filterMap (fun a => root a.evidence)).count x = 1 := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl,nodup⟩,args⟩,single⟩ := h
  exact ⟨rfl,nodup,(arity _ _ _ args).1,(arity _ _ _ args).2,
    fun x hx => ⟨by simp [remaining,hx],single x hx⟩⟩

-- A readiness event represents "if !IsWindowReady() {return}" with
-- no other effects. The failure continuation terminates there.
inductive Phase where
  | cold | pending | ready | drawing | closed
  deriving DecidableEq
inductive Window where
  | init | guardReady | beginFrame | text | endFrame | close
  deriving DecidableEq

def signature : Window → List Mode
  | .init => [.value,.value,.retainStatic]
  | .text => [.borrow,.value,.value,.value,.value]
  | _ => []

def transition : Phase → Window → Option Phase
  | .cold, .init => some .pending
  | .pending, .guardReady => some .ready
  | .ready, .beginFrame => some .drawing
  | .drawing, .text => some .drawing
  | .drawing, .endFrame => some .ready
  | .ready, .close => some .closed
  | _, _ => none

def run : Phase → List Window → Option Phase
  | p, [] => some p
  | p, x::xs => (transition p x).bind fun q => run q xs

theorem split_path (p : Phase) (xs ys : List Window) :
    run p (xs ++ ys) = (run p xs).bind (fun q => run q ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, run]
    cases transition p x with
    | none => rfl
    | some q => exact ih q

theorem inside_frame (xs ys : List Window)
    (ok : run .cold (xs ++ .text :: ys) = some .closed) :
    run .cold xs = some .drawing := by
  rw [split_path] at ok
  cases h : run .cold xs with
  | none => simp_all
  | some p =>
    cases p <;> simp_all [run,transition]

theorem guarded (w : Window) (xs : List Window) (ok : run .cold (w::xs) = some .closed) :
    w = .init ∧ ∃ tail, xs = .guardReady :: tail := by
  cases w <;> simp_all [run,transition]
  cases xs with
  | nil => contradiction
  | cons first rest => cases first <;> simp_all [run,transition]

end ThorForeign
