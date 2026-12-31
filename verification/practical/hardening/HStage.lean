import HDispatch

namespace Practical.Hardening.Stage
set_option autoImplicit false

variable {K : Type} [DecidableEq K]

-- Nodes are fully specialized declarations. Edges include every required
-- body, checked result producer, contract, callback and worker dependency.
inductive Reach (deps : K → List K) (roots : List K) : K → Prop where
  | root {k} : k ∈ roots → Reach deps roots k
  | use {k j} : Reach deps roots k → j ∈ deps k → Reach deps roots j

def closed (deps : K → List K) (xs : List K) :=
  xs.all fun k => (deps k).all (· ∈ xs)

def more (u : List K) (deps : K → List K) (xs : List K) :=
  u.filter fun k => decide (k ∈ xs ∨ k ∈ xs.flatMap deps)

def expand (u : List K) (d : K → List K) : Nat → List K → List K
  | 0, xs => xs
  | fuel+1, xs => if closed d xs then xs else expand u d fuel (more u d xs)

def plan (u : List K) (d : K → List K) (roots : List K) :=
  expand u d u.length (u.filter (· ∈ roots))

def helper (u : List K) (d : K → List K) (roots : List K) (ok : K → Bool) :=
  let active := plan u d roots
  roots.all (· ∈ active) && closed d active && active.all ok

theorem noExtra (u : List K) (d : K → List K) (roots : List K) (k : K)
    (h : k ∈ plan u d roots) : Reach d roots k := by
  suffices ∀ n xs, (∀ j ∈ xs, Reach d roots j) → k ∈ expand u d n xs → Reach d roots k by
    exact this u.length _ (fun _ m => .root (of_decide_eq_true (List.mem_filter.mp m).2)) h
  intro n
  induction n with
  | zero => exact fun xs all hx => all k hx
  | succ n ih =>
    intro xs cert member
    rw [expand] at member
    split at member
    · exact cert k member
    apply ih _ _ member
    intro j mem
    rcases of_decide_eq_true (List.mem_filter.mp mem).2 with old | new
    · exact cert j old
    obtain ⟨a,ha,edge⟩ := List.mem_flatMap.mp new
    exact .use (cert _ ha) edge

theorem required {u roots : List K} {d : K → List K} {ok : K → Bool}
    (pass : helper u d roots ok) {k : K} (path : Reach d roots k) :
    k ∈ plan u d roots ∧ ok k := by
  simp only [helper,closed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  suffices k ∈ plan u d roots from ⟨this,pass.2 k this⟩
  induction path with
  | root h => exact pass.1.1 _ h
  | use _ edge ih => exact pass.1.2 _ ih _ edge

theorem grows {xs u : List K} {d : K → List K} (sub : xs ⊆ u) :
    xs ⊆ more u d xs := by
  intro k h
  exact List.mem_filter.mpr ⟨sub h,decide_eq_true (Or.inl h)⟩

-- With a closed finite graph each unsuccessful sweep adds a new node.
-- This includes mutually recursive components and repeated edges.
theorem complete {u : List K} {d : K → List K} (unique : u.Nodup)
    (known : ∀ i ∈ u, d i ⊆ u) (n : Nat) (xs : List K)
    (sub : xs ⊆ u) (once : xs.Nodup) (fuel : u.length ≤ n + xs.length) :
    xs ⊆ expand u d n xs ∧ closed d (expand u d n xs) := by
  induction n generalizing xs with
  | _ =>
    by_cases ready : closed d xs
    · simp [expand,ready]
    · obtain ⟨a,ha,b,hb,missing⟩ : ∃ a ∈ xs, ∃ b ∈ d a, b ∉ xs := by
        have m := ready
        simp only [closed,List.all_eq_true,decide_eq_true_eq,Classical.not_forall] at m
        obtain ⟨i,mem,j,edge,miss⟩ := m
        exact ⟨i,mem,j,edge,miss⟩
      have inside : b ∈ more u d xs := List.mem_filter.mpr
        ⟨known _ (sub ha) hb,decide_eq_true (.inr (List.mem_flatMap.mpr ⟨a,ha,hb⟩))⟩
      have plus : b::xs ⊆ more u d xs := List.cons_subset.mpr ⟨inside,grows sub⟩
      have bigger := (List.nodup_cons.mpr ⟨missing,once⟩).length_le_of_subset plus
      have nextSub : more u d xs ⊆ u := List.filter_sublist.subset
      have distinct : (more u d xs).Nodup := unique.sublist List.filter_sublist
      have cap := distinct.length_le_of_subset nextSub
      simp only [List.length_cons] at bigger
      first
      | omega
      | rename_i n ih
        obtain ⟨hold,done⟩ := ih _ nextSub distinct (by omega)
        simp only [expand,ready]
        exact ⟨List.Subset.trans (grows sub) hold,done⟩

theorem exactHelper (u : List K) (d : K → List K) (roots : List K) (ok : K → Bool)
    (unique : u.Nodup) (known : ∀ i ∈ u, d i ⊆ u) (start : roots ⊆ u) :
    helper u d roots ok ↔ ∀ i, Reach d roots i → ok i := by
  refine ⟨fun pass i path => (required pass path).2,?_⟩
  intro all
  have base := complete unique known u.length (u.filter (· ∈ roots))
    List.filter_sublist.subset (unique.sublist List.filter_sublist) (by omega)
  simp only [helper,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨⟨fun _ h => base.1 (List.mem_filter.mpr ⟨start h,decide_eq_true h⟩),base.2⟩,
    fun k h => all _ (noExtra _ _ _ k h)⟩

theorem whole (u : List K) (d : K → List K) (ok : K → Bool)
    (unique : u.Nodup) (known : ∀ i ∈ u, d i ⊆ u) :
    helper u d u ok = u.all ok := by
  apply Bool.eq_iff_iff.mpr
  rw [exactHelper u d u ok unique known (by exact fun _ h => h),List.all_eq_true]
  constructor
  · exact fun h k m => h k (.root m)
  · intro all k h
    apply all k
    induction h with
    | root m => exact m
    | use _ edge ih => exact known _ ih edge

end Practical.Hardening.Stage
