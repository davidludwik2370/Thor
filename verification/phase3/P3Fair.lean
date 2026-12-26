import PhaseTwo

/- The current invocation gets execution time. Every continually ready
   compiler task is eventually offered service. An offer to an unavailable
   task has no effect. Model task identifiers by natural numbers, with no
   fixed worker count or upper bound on waiting time. This says nothing
   about termination of tasks themselves or schedules of user programs. -/
namespace Production.Schedule
open PartC
set_option autoImplicit false

def Fair (choices : Nat → Nat) :=
  ∀ task after, ∃ tick, after ≤ tick ∧ choices tick = task

def allowed (a : Attempt) := Fair a.choices

-- Offer 0 through 2n within the nth square interval.
def sweep (tick : Nat) := tick - tick.sqrt * tick.sqrt

theorem reaches {task n : Nat} (bound : task ≤ n) :
    sweep (n*n + task) = task := by
  have exactRoot : (n*n + task).sqrt = n := by
    apply Nat.le_antisymm
    · apply Classical.byContradiction; intro h
      have lt := Nat.mul_self_le_mul_self (show n+1 ≤ (n*n + task).sqrt by omega)
      have le := Nat.sqrt_le (n*n + task)
      rw [Nat.succ_mul,Nat.mul_succ] at lt
      omega
    · apply Classical.byContradiction; intro h
      have le := Nat.mul_self_le_mul_self (show (n*n + task).sqrt.succ ≤ n by omega)
      have lt := Nat.lt_succ_sqrt (n*n + task)
      omega
  simp [sweep,exactRoot]

theorem fair : Fair sweep := by
  intro task after
  let n := after + task + 1
  refine ⟨n*n + task,?_,reaches (by unfold n; omega)⟩
  have h := Nat.mul_le_mul_left n (show 1 ≤ n by unfold n; omega)
  rw [Nat.mul_one] at h
  unfold n at *
  omega

def extend (decisions : List Nat) (tick : Nat) :=
  decisions[tick]?.getD (sweep (tick - decisions.length))

theorem extendsAny (decisions : List Nat) :
    Fair (extend decisions) ∧ ∀ i, (h : i < decisions.length) →
      extend decisions i = decisions[i] := by
  constructor
  · intro task after
    obtain ⟨tick,late,reply⟩ := fair task after
    refine ⟨tick + decisions.length,by omega,?_⟩
    simp [extend,reply]
  · intro i h
    simp [extend,h]

theorem anyHistory (p : Platform) (edits : List Edit) (interference : Nat → List Edit)
    (decisions : List Nat) :
    ∃ a : Attempt, allowed a ∧ a.platform = p ∧ a.past = edits ∧ a.concurrent = interference ∧
      ∀ i, (h : i < decisions.length) → a.choices i = decisions[i] :=
  ⟨⟨p,edits,interference,extend decisions⟩,(extendsAny decisions).1,rfl,rfl,rfl,
    (extendsAny decisions).2⟩

theorem starvation {choices task after}
    (lost : ∀ t : Nat, after ≤ t → choices t ≠ task) : ¬Fair choices := by
  intro ok
  obtain ⟨t,late,eq⟩ := ok task after
  exact lost t late eq

example : ¬Fair (fun _ => 0) := starvation (task := 1) (after := 0) fun _ _ => by decide
example : extend [2,2,0,77] 3 = 77 := by decide +kernel

end Production.Schedule
