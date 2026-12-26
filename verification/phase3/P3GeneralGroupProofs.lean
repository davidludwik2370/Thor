import P3GeneralSurface

namespace Production.Standard.General.Reference.Surface
open PartC
set_option autoImplicit false

namespace StaticGroup

-- No binder or initializer disappears through List.zip. The source
-- nodes themselves (and thus the defining spans) survive distribution.
theorem distributed {g : Group} {values rows : Choice.Rows}
    (ok : discharge g values = some rows) :
    values.length = g.names.length ∧
    rows.map List.head? = g.names.map some ∧
    rows.map (·.drop 3) = values := by
  simp [discharge,Option.bind_eq_some_iff,guard,failure] at ok
  obtain ⟨⟨len,_⟩,rfl⟩ := ok
  have left := List.map_fst_zip (l₁ := g.names) (l₂ := values) (by omega)
  have right := List.map_snd_zip (l₁ := g.names) (l₂ := values) (by omega)
  refine ⟨len,?_,?_⟩
  · have h := congrArg (List.map some) left
    rw [List.map_map] at h ⊢
    exact h
  · rw [List.map_map]
    exact right

theorem noPartialResult {g : Group} {values : Choice.Rows}
    (wrong : values.length ≠ g.names.length ∨ values.any List.isEmpty = true) :
    discharge g values = none := by
  rcases wrong with h|h <;> simp [discharge,h,guard]

-- Opening a group costs one unit, no matter how many individual
-- definitions have to wait for later passes.
theorem openingCost {g : Group} {values rows : Choice.Rows}
    (colon : g.colon.text = ":") (ok : discharge g values = some rows) :
    budget id rows = g.names.length := by
  simp [discharge,Option.bind_eq_some_iff,guard,failure] at ok
  obtain ⟨⟨len,_⟩,rfl⟩ := ok
  unfold budget
  rw [List.map_map]
  have single (pair : Calls.Node × Choice.Terms) :
      cost (pair.1::g.colon::g.sep::pair.2) = 1 := by
    simp [cost,parse,colon,guard,failure]
  have units (pairs : List (Calls.Node × Choice.Terms)) :
      (pairs.map (fun _ => (1 : Nat))).sum = pairs.length := by
    induction pairs with
    | nil => rfl
    | cons p ps ih => simp [ih,Nat.add_comm]
  simp [Function.comp_def,single,units,len]

end StaticGroup

-- Neither file visibility nor the budget for inspecting original
-- source depends on which arm is selected.
theorem expansionOrigin {c : Globals} {r : Row} {rows : List Row}
    (ok : expandRow c r = some rows) :
    ∀ child ∈ rows, child = {r with terms := child.terms} := by
  unfold expandRow at ok
  obtain ⟨g,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨parts,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  intro child mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

namespace Lexical

theorem localPositive (r : Terms) (rs : List Terms) : 0 < pendingCost (r::rs) := by
  simp only [pendingCost,StaticGroup.budget,List.map_cons,List.sum_cons]
  unfold StaticGroup.cost
  split <;> omega

theorem enoughPasses (add : Define) (s : Scope) (rows : List Terms) (n m : Nat)
    (a : pendingCost rows ≤ n) (b : pendingCost rows ≤ m) :
    constants add n s rows = constants add m s rows := by
  induction n generalizing s rows m with
  | zero =>
    cases rows with
    | nil => cases m <;> rfl
    | cons r rs => exact False.elim (Nat.not_lt_of_le a (localPositive r rs))
  | succ n ih =>
    cases rows with
    | nil => cases m <;> rfl
    | cons r rs =>
      cases m with
      | zero => exact False.elim (Nat.not_lt_of_le b (localPositive r rs))
      | succ m =>
        simp only [constants]
        obtain ⟨d,ys⟩ := pass add s (r::rs)
        by_cases small : pendingCost ys.reverse < pendingCost (r::rs)
        · simpa [small,guard] using ih d ys.reverse m (by omega) (by omega)
        · simp [small,guard,failure]

end Lexical
end Production.Standard.General.Reference.Surface
