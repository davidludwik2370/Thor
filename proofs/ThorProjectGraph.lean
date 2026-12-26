import ThorProjectPaths

/- Compute the least closed set, including dangling vertices. Bounds
   come from the graph, never a compiler search heuristic. -/
namespace ThorProjectGraph
open ThorProjectPaths
abbrev Graph := List (Dir × List Dir)

def next (g : Graph) (d : Dir) :=
  g.flatMap fun row => if row.1 = d then row.2 else []

inductive Reaches (g : Graph) (root : Dir) : Dir → Prop where
  | start : Reaches g root root
  | step {a b} : Reaches g root a → b ∈ next g a → Reaches g root b

def unique : List Dir → List Dir
  | [] => []
  | d::ds => let us := unique ds; if d ∈ us then us else d::us

theorem distinct (ds) : (unique ds).Nodup := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    simp only [unique]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem member (d ds) : d ∈ unique ds ↔ d ∈ ds := by
  induction ds generalizing d with
  | nil => simp [unique]
  | cons x xs ih =>
    simp only [unique]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun t => t.elim (fun e => e ▸ (ih x).mp h) id⟩
    · simp [ih]

def grow (g : Graph) (ds : List Dir) := unique (ds ++ ds.flatMap (next g))
def Closed (g : Graph) (ds : List Dir) :=
  ∀ a ∈ ds, ∀ b ∈ next g a, b ∈ ds

theorem adds (g ds d) :
    d ∈ grow g ds ↔ d ∈ ds ∨ ∃ x ∈ ds, d ∈ next g x := by
  simp only [grow,member,List.mem_append,List.mem_flatMap]

def rounds (g : Graph) (root : Dir) : Nat → List Dir
  | 0 => [root]
  | n+1 => grow g (rounds g root n)

def vertices (g : Graph) (root : Dir) := root :: g.flatMap Prod.snd

theorem sound {g root n d} (h : d ∈ rounds g root n) : Reaches g root d := by
  induction n generalizing d with
  | zero => simp [rounds] at h; exact h ▸ .start
  | succ n ih =>
    rw [rounds,adds] at h
    rcases h with h | ⟨p,h,e⟩
    · exact ih h
    · exact .step (ih h) e

theorem finite {g root d} (h : Reaches g root d) : d ∈ vertices g root := by
  cases h with
  | start => exact List.mem_cons_self
  | step _ e =>
    obtain ⟨row,mem,edge⟩ := List.mem_flatMap.mp e
    split at edge
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨row,mem,edge⟩)
    · contradiction

theorem base (g root n) : root ∈ rounds g root n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih => exact (adds ..).mpr (.inl ih)

theorem saturated {g root n} (h : Closed g (rounds g root n)) {d}
    (r : Reaches g root d) : d ∈ rounds g root n := by
  induction r with
  | start => exact base ..
  | step _ e ih => exact h _ ih _ e

theorem growth (g root n) :
    Closed g (rounds g root n) ∨ n < (rounds g root n).length := by
  induction n with
  | zero => exact .inr (by simp [rounds])
  | succ n ih =>
    by_cases h : Closed g (rounds g root n)
    · left
      intro a ha b hb
      exact (adds ..).mpr (.inl (saturated h (.step (sound ha) hb)))
    right
    have gap := ih.resolve_left h
    unfold Closed at h
    simp only [Classical.not_forall] at h
    obtain ⟨a,ha,b,hb,miss⟩ := h
    have nd : (rounds g root n).Nodup := by
      cases n with
      | zero => simp [rounds]
      | succ => exact distinct _
    have more : b :: rounds g root n ⊆ rounds g root (n+1) := by
      intro d hd
      apply (adds ..).mpr
      rcases List.mem_cons.mp hd with rfl|m
      · exact .inr ⟨a,ha,hb⟩
      · exact .inl m
    have bigger := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset more
    rw [List.length_cons] at bigger
    omega

def closure (g : Graph) (root : Dir) := rounds g root (vertices g root).length

theorem once (g root) : (closure g root).Nodup := distinct _

theorem exact_closure (g root d) : d ∈ closure g root ↔ Reaches g root d := by
  have bound := (once g root).length_le_of_subset
    (show closure g root ⊆ vertices g root from fun _ m => finite (sound m))
  exact ⟨sound,saturated ((growth ..).resolve_right (Nat.not_lt.mpr bound))⟩

def cyclic (g : Graph) (d : Dir) :=
  (next g d).any fun e => (closure g e).contains d

theorem cycle (g d) : cyclic g d ↔ ∃ e ∈ next g d, Reaches g e d := by
  simp [cyclic,exact_closure]

end ThorProjectGraph
