import P3HostTrace

/- The host is an operational input. It does not answer a question of the
   form "is this a possible behavior of the published file?" or "does this
   parent forward the requested outcome?". Keep the external instruction
   interpretation separate from Thor's command laws. -/
namespace Production.Standard.Provision.Process
open PartC Native
set_option autoImplicit false

structure Engine where
  State : Type
  load : Platform → Binary → Context → State
  tick : Dynamics State

def Engine.runs (m : Engine) (p : Platform) (img : Binary) (ctx : Context) :=
  Observed m.tick (m.load p img ctx)

-- The resumed parent receives the process result, never the child's
-- effect trace, memory, expected shell status or Thor program. A live
-- child supplies no exit notification. Abnormal termination is a
-- distinct signal, not an ordinary successful return.
inductive Notification where
  | alive
  | exited (status : Int)
  | abnormal
  deriving DecidableEq

def notify : Observation → Notification
  | .finite _ (.returned _) _ => .exited 0
  | .finite _ (.exit n) _ => .exited n
  | .finite _ (.trapped ..) _ | .finite _ (.failed _) _ => .abnormal
  | .silent _ | .infinite _ => .alive

inductive Post (S : Type) where
  | next (q : S)
  | exit (code : Int)
  | failed

-- Only internal post-handoff work is silent. A second spawn, a source
-- write or a new observed compiler event cannot be hidden in this suffix.
-- Use the fixed external schedule, as in the original compiler prefix.
structure Parent where
  State : Type
  step : State → Notification → Post State

namespace Parent
variable {m : Parent} {msg : Notification} {state : m.State} {code : Int}

inductive Stops (m : Parent) (msg : Notification) : m.State → Int → Prop where
  | done {q n} (result : m.step q msg = .exit n) : Stops m msg q n
  | more {q r n} (move : m.step q msg = .next r) (rest : Stops m msg r n) : Stops m msg q n

def Continues (m : Parent) (msg : Notification) (q : m.State) :=
  ∃ trace : Nat → m.State, trace 0 = q ∧ ∀ i, m.step (trace i) msg = .next (trace (i+1))

def Outcome (m : Parent) (q : m.State) (msg : Notification) : Option Int → Prop
  | some n => Stops m msg q n
  | none => Continues m msg q

theorem unique (h : m.Stops msg state code) {other} (k : m.Stops msg state other) :
    code = other := by
  induction h with
  | done stop =>
    cases k with
    | done out => rw [stop] at out; injection out
    | more step _ => rw [stop] at step; contradiction
  | more step _ ih =>
    cases k with
    | done out => rw [step] at out; contradiction
    | more next rest =>
      rw [step] at next
      cases next
      exact ih rest

theorem disjoint (h : m.Stops msg state code) : ¬ m.Continues msg state := by
  induction h with
  | done stop =>
    rintro ⟨path,rfl,moves⟩
    rw [moves] at stop
    contradiction
  | more step _ ih =>
    rintro ⟨path,rfl,moves⟩
    rw [moves] at step
    cases step
    exact ih ⟨fun i => path (i+1),rfl,fun i => moves (i+1)⟩

theorem exactStatus {one two} (first : m.Outcome state msg one) (second : m.Outcome state msg two) :
    one = two := by
  cases one <;> cases two
  · rfl
  · exact (disjoint second first).elim
  · exact (disjoint first second).elim
  · exact congrArg some (unique first second)

end Parent

-- Process images with a trusted external loader. Distinct byte images
-- enter independently. Changing only the claimed observation cannot
-- change the start state or select a second execution relation.
theorem finite {m : Engine} {p img ctx es why last} :
    m.runs p img ctx (.finite es why last) ↔
    ∃ q, Steps m.tick (m.load p img ctx) es q ∧ m.tick q (.halt why last) := Iff.rfl

theorem infinite {m : Engine} {p img ctx out} (h : m.runs p img ctx (.infinite out)) :
    ∃ path : Nat → m.State, ∀ n, Steps m.tick (m.load p img ctx) ((List.range n).map out) (path n) :=
  coherentPrefixes (m := m.tick) h

end Production.Standard.Provision.Process
