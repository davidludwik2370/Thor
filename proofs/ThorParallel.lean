/- Nonempty pmap uses a positive worker count capped at the job count.
   Each chunk gets the quotient plus one for the first remainder workers.
   These are mathematical extents. Successful workers and the local fallback
   run their assigned chunk once. Scheduling and native joins are trusted. -/
namespace ThorParallel

def cut (n w i : Nat) := i * (n / w) + min i (n % w)
def owns (n w i j : Nat) := i < w ∧ cut n w i ≤ j ∧ j < cut n w (i+1)

theorem next (n w i : Nat) :
    cut n w (i+1) = cut n w i + n / w + (if i < n % w then 1 else 0) := by
  unfold cut
  rw [Nat.succ_mul]
  split <;> omega

theorem monotone (n w i j : Nat) (h : i ≤ j) : cut n w i ≤ cut n w j := by
  unfold cut
  have := Nat.mul_le_mul_right (n / w) h
  omega

theorem finish (n w : Nat) (h : 0 < w) : cut n w w = n := by
  rw [cut, Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt n h)), Nat.add_comm, Nat.mod_add_div]

theorem disjoint (n w i j x : Nat) (a : owns n w i x) (b : owns n w j x) : i = j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim ((Nat.not_le_of_lt a.2.2) (Nat.le_trans (monotone n w (i+1) j h) b.2.1))
  · exact h
  · exact False.elim ((Nat.not_le_of_lt b.2.2) (Nat.le_trans (monotone n w (j+1) i h) a.2.1))

theorem cover (n w j : Nat) (hw : 0 < w) (hj : j < n) :
    ∃ i, owns n w i j ∧ ∀ k, owns n w k j → k = i := by
  have span : ∀ m, m ≤ w → j < cut n w m → ∃ i, owns n w i j := by
    intro m
    induction m with
    | zero => simp [cut]
    | succ m ih =>
      intro hm h
      by_cases prev : j < cut n w m
      · exact ih (by omega) prev
      · exact ⟨m,hm,by omega,h⟩
  obtain ⟨i,a⟩ := span w (Nat.le_refl _) (by rwa [finish n w hw])
  exact ⟨i,a,fun k b => disjoint n w k i j b a⟩

-- Task allocation can fail for the entire batch. Creation can independently
-- fail for any nonzero chunk. Chunk zero always runs on the caller.
def remote (tasks : Bool) (created : Nat → Bool) (i : Nat) :=
  tasks && i != 0 && created i
def localRun (tasks : Bool) (created : Nat → Bool) (i : Nat) :=
  !tasks || i == 0 || !(created i)
def joined (tasks : Bool) (created : Nat → Bool) (i : Nat) :=
  i != 0 && tasks && created i

theorem fallback (tasks : Bool) (created : Nat → Bool) (i : Nat) :
    (localRun tasks created i = !remote tasks created i) ∧
      joined tasks created i = remote tasks created i := by
  cases tasks <;> cases i <;> simp [localRun,remote,joined]

theorem in_bounds (n w i j : Nat) (a : owns n w i j) :
    cut n w (i+1) ≤ n ∧ j < n := by
  have h := monotone n w (i+1) w a.1
  rw [finish n w (Nat.zero_lt_of_lt a.1)] at h
  exact ⟨h, Nat.lt_of_lt_of_le a.2.2 h⟩

-- Invalid requests trap even on an empty input. Missing work storage
-- collapses a nonempty partition to one chunk. Missing task storage
-- preserves the original partition and schedules the chunks locally.
def workers (n : Nat) (requested cores : Int) (threads nested workStorage : Bool) :
    Option Nat :=
  if requested < 0 then none
  else if n = 0 then some 0
  else if !threads || nested || !workStorage then some 1
  else some (min n (max 1 (if requested = 0 then cores else requested).toNat))

theorem count_bounds (n w : Nat) (r c : Int) (t d s : Bool)
    (hw : workers n r c t d s = some w) :
    0 ≤ r ∧ w ≤ n ∧ (w = 0 ↔ n = 0) := by
  unfold workers at hw
  split at hw
  · contradiction
  split at hw
  · simp only [Option.some.injEq] at hw
    omega
  split at hw <;> simp only [Option.some.injEq] at hw <;> omega

theorem schedule (n w j : Nat) (r c : Int) (t d s tasks : Bool) (created : Nat → Bool)
    (hw : workers n r c t d s = some w) (hj : j < n) :
    ∃ i, owns n w i j ∧ (∀ k, owns n w k j → k = i) ∧
      (localRun tasks created i = !remote tasks created i) ∧
      joined tasks created i = remote tasks created i := by
  have bounds := count_bounds n w r c t d s hw
  obtain ⟨i,hi,unique⟩ := cover n w j (by omega) hj
  exact ⟨i, hi, unique, fallback tasks created i⟩
end ThorParallel
