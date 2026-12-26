import P3WorkerRuntime

namespace Production.Standard.Workers
open PartC
set_option autoImplicit false

private theorem beforeEnd {n k x : Nat} (count : Nat)
    (hit : x < boundary n k count) : ∃ i, i < count ∧ (piece n k i).inside x := by
  induction count with
  | zero => simp [boundary] at hit
  | succ count earlier =>
    by_cases found : x < boundary n k count
    · obtain ⟨i,old,has⟩ := earlier found
      exact ⟨i,by omega,has⟩
    · exact ⟨count,Nat.lt_succ_self _,Nat.le_of_not_gt found,hit⟩

theorem coverage {n k x : Nat} (jobs : 0 < k) (index : x < n) :
    ∃ i, i < k ∧ (piece n k i).inside x ∧ ∀ j, (piece n k j).inside x → j = i := by
  have last : x < boundary n k k := by rwa [(limits jobs).2]
  obtain ⟨i,small,inside⟩ := beforeEnd k last
  refine ⟨i,small,inside,?_⟩
  intro j inOther
  rcases Nat.lt_trichotomy i j with left | same | right
  · have stop := previous (size := n) (jobs := k) left
    exact False.elim (Nat.not_le_of_lt inside.2 (Nat.le_trans stop inOther.1))
  · exact same.symm
  · have stop := previous (size := n) (jobs := k) right
    exact False.elim (Nat.not_le_of_lt inOther.2 (Nat.le_trans stop inside.1))

theorem contained {n k i : Nat} (jobs : 0 < k) (bounded : k ≤ n) (index : i < k) :
    (piece n k i).lo < (piece n k i).hi ∧ (piece n k i).hi ≤ n := by
  have pos := Nat.div_pos bounded jobs
  have step : boundary n k i < boundary n k (i+1) := by
    unfold boundary
    rw [Nat.mul_succ]
    omega
  refine ⟨step,?_⟩
  change boundary n k (i+1) ≤ n
  have last : boundary n k (i+1) ≤ boundary n k k := by
    unfold boundary
    exact Nat.add_le_add (Nat.mul_le_mul_left _ index) (by omega)
  rwa [(limits jobs).2] at last

-- There can be any number of outstanding reads or disjoint range jobs,
-- and the completion order need not match creation order.
def compatible (q : Active) :=
  q.Pairwise fun first second =>
    second.job ≠ first.job ∧
      (second.allocation = first.allocation → second.mode.compatible first.mode = true)

theorem compatibleReserve {q t how result} (was : compatible q)
    (added : reserve q t how = some result) : compatible result := by
  rw [(retained added).1]
  exact List.pairwise_cons.mpr ⟨(retained added).2.2.2,was⟩

theorem compatibleComplete {q key take rest} (was : compatible q)
    (done : complete q key take = some rest) : compatible rest := by
  unfold complete at done
  split at done <;> try contradiction
  rename_i t _
  simp [guard,Option.bind_eq_some_iff] at done
  rw [← done.2]
  exact List.Pairwise.filter _ was

theorem readerFamily {q : Active} {key} :
    parent q key false = true ↔ ∀ j ∈ q, j.allocation = key → j.mode = .read := by
  simp [parent]
  constructor
  · intro all j mem same
    exact (all j mem).resolve_left (fun diff => diff same)
  · intro all j mem
    by_cases same : j.allocation = key
    · exact .inr (all j mem same)
    · exact .inl same

-- Selection of the parent at a wait can only run a pending callback
-- for this exact job. Neither a transfer nor the next statement can
-- take the place of the wait.
theorem mustWait (s : State) (p : Site) (k : Nat) (take : Bool) (coin i : Nat)
    (active : s.remote.findIdx? (·.id == k) = some i) :
    let current := {s with todo := .command (.finish p k take)::s.todo}
    parentStep current coin = pick current i ∧ ∃ l, s.remote[i]? = some l ∧ l.id = k := by
  dsimp only
  constructor
  · simp only [parentStep,active]
  · obtain ⟨lt,same,_⟩ := List.findIdx?_eq_some_iff_getElem.mp active
    exact ⟨s.remote[i], List.getElem?_eq_getElem lt, beq_iff_eq.mp same⟩

end Production.Standard.Workers
