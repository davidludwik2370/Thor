import P3NumberProofs

namespace Production.Standard.Numbers
open PartC
set_option autoImplicit false

def Valid (s : Slots) := s.active.Nodup ∧ ∀ b ∈ s.active, b.slot < s.next

theorem validStep {s t : Slots} {op : Op} (v : Valid s)
    (passed : s.step op = some t) : Valid t := by
  cases op <;> simp [Slots.step] at passed
  · exact passed.2 ▸ v
  · obtain ⟨fresh,rfl⟩ := passed
    constructor
    · exact List.nodup_cons.mpr ⟨fun h => (Nat.ne_of_lt (v.2 _ h)) fresh, v.1⟩
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | old
      · simp [fresh]
      · exact Nat.lt_succ_of_lt (v.2 b old)
  · obtain ⟨_,rfl⟩ := passed
    exact ⟨v.1.erase _,fun b mem => v.2 b (List.mem_of_mem_erase mem)⟩
  · exact passed ▸ v

theorem always {ops : List Op} {s t : Slots} (v : Valid s)
    (ok : ops.foldlM Slots.step s = some t) : Valid t := by
  induction ops generalizing s with
  | nil => simp at ok; subst t; exact v
  | cons op tail ih =>
    obtain ⟨mid,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (validStep v h) rest

theorem cannotResume {b : Binding} {s t : Slots} {ops : List Op}
    (past : b.slot < s.next) (gone : b ∉ s.active)
    (ok : ops.foldlM Slots.step s = some t) : b ∉ t.active := by
  induction ops generalizing s with
  | nil => simp at ok; subst t; exact gone
  | cons op tail ih =>
    obtain ⟨mid,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    apply ih _ _ rest
    · exact Nat.lt_of_lt_of_le past (generations (ops := [op]) (by simpa using h))
    · cases op <;> simp [Slots.step] at h
      · exact h.2 ▸ gone
      · obtain ⟨fresh,rfl⟩ := h
        intro mem
        rcases List.mem_cons.mp mem with rfl | old
        · exact (Nat.ne_of_lt past) fresh
        · exact gone old
      · rw [← h.2]
        exact fun mem => gone (List.mem_of_mem_erase mem)
      · exact h ▸ gone

-- Applies across any number of assignments, including later reuse
-- of the same variable name with the same mathematical value.
theorem retired {ops earlier middle later : List Op} {p : Site} {b : Binding}
    (good : complete ops = true)
    (cut : ops = earlier ++ .release p b :: (middle ++ later)) :
    ∃ t, (earlier ++ .release p b :: middle).foldlM Slots.step {} = some t ∧
      b ∉ t.active ∧ b.slot < t.next := by
  obtain ⟨s,last,before,after,_⟩ := everyPrefix good cut
  have v := always (by simp [Valid]) before
  obtain ⟨mid,h,rest⟩ := Option.bind_eq_some_iff.mp after
  simp [Slots.step] at h
  obtain ⟨present,rfl⟩ := h
  rw [List.foldlM_append] at rest
  obtain ⟨t,run,_⟩ := Option.bind_eq_some_iff.mp rest
  have old : b.slot < (Slots.mk s.next (s.active.erase b)).next := v.2 _ present
  refine ⟨t,?_,cannotResume old (v.1.not_mem_erase) run,Nat.lt_of_lt_of_le old (generations run)⟩
  simp [List.foldlM_append,before,Slots.step,present,run]

end Production.Standard.Numbers
