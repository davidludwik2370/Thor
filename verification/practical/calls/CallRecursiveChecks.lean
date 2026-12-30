import CallTable

namespace Practical.Calls.Recursive
open Stack Table
set_option autoImplicit false

-- Alternating handlers take the ticket. Either delegate or consume it
-- once, including a branch which can trap instead of returning.
inductive Phase where
  | live | spent | reused
  deriving DecidableEq
open Phase

def moves (repeatFree missing : Bool) (k : Bool) : Phase → List (Move Bool Phase)
  | live =>
    if k && missing then [] else
    [.invoke (!k) live (fun r => if repeatFree && k then reused else r), .step spent, .trap]
  | spent => [.done]
  | reused => [.step spent]

def handlers (again := false) (missing := false) : Block Bool Phase :=
  ⟨moves again missing, fun _ s _ => decide (s ≠ reused)⟩

def entries : Rows Bool Phase :=
  [⟨false,live,live⟩,⟨true,live,live⟩,⟨false,live,spent⟩,⟨true,live,spent⟩]
def solved := summary (handlers) entries
def fixed (xs : Rows Bool Phase) := some xs
def toggle (xs : Rows Bool Phase) := if xs.isEmpty then some entries else some []
def complete (xs : Rows Bool Phase) := if xs.isEmpty then some entries else some xs

theorem success : search handlers complete 2 [] = some entries := by decide

theorem alternating {q} (ran : Prefix (program handlers) false live q) (i : Nat) :
    q.now ≠ reused ∧ (q.stack = [] → (program handlers).next q.key q.now i = .done →
      q.now = spent) := by
  have ok := (accepted success).2
  have init : solved.enter false live := List.mem_cons_self
  have legal := (attempted ok init ran i).1
  change decide (q.now ≠ reused) = true at legal
  refine ⟨of_decide_eq_true legal,fun rest endOf => ?_⟩
  have post := (returns ok init ran rest endOf).2
  cases h : q.now <;> rw [h] at post <;> first | rfl | contradiction

theorem arbitraryDepth (n : Nat) : ∃ q, Prefix (program handlers) false live q ∧
    q.stack.length = n ∧ q.now = live := by
  induction n with
  | zero => exact ⟨_,.start,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨q,ran,size,h⟩ := ih
    have call : (program handlers).next q.key q.now 0 =
        .invoke (!q.key) live (fun r => if false && q.key then reused else r) := by
      rw [h]; cases q.key <;> rfl
    exact ⟨_,.next ran (.push call),congrArg Nat.succ size,rfl⟩

theorem reject :
    search handlers toggle 7 [] = none ∧ search handlers complete 1 [] = none ∧
    search handlers (fun _ => none) 3 entries = none ∧
    search (handlers true) fixed 1 entries = none ∧
    search (handlers true) fixed 1 (⟨true,live,reused⟩::entries) = none ∧
    search (handlers false true) fixed 1 entries = none ∧
    search handlers fixed 1 (entries.take 2) = none ∧
    search handlers fixed 1 (entries.drop 1) = none := by decide

theorem entryCheck :
    certify handlers complete 2 [] false live ∧
    ¬certify handlers fixed 1 [] false live ∧
    ¬certify handlers complete 2 [] false spent ∧
    ¬certify (handlers true) complete 2 [] false live := by decide

end Practical.Calls.Recursive
