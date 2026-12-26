import P3NumberRuntime

namespace Production.Standard.Numbers
open PartC
set_option autoImplicit false

-- Any cut is admissible, including one between evaluation of the right
-- sides and retirement of the old destinations.
theorem everyPrefix {ops earlier later : List Op} (good : complete ops = true)
    (parts : ops = earlier ++ later) :
    ∃ s t, earlier.foldlM Slots.step {} = some s ∧
      later.foldlM Slots.step s = some t ∧ t.active = [] := by
  simp only [complete,parts,List.foldlM_append] at good
  cases r : earlier.foldlM Slots.step {} with
  | none => simp [r] at good
  | some s =>
    cases h : later.foldlM Slots.step s with
    | none => simp [r,h] at good
    | some t =>
      refine ⟨s,t,rfl,h,?_⟩
      simpa [r,h] using good

theorem live {ops earlier later : List Op} {p : Site} {b : Binding}
    (good : complete ops = true)
    (parts : ops = earlier ++ .read p b :: later ∨ ops = earlier ++ .release p b :: later) :
    ∃ s, earlier.foldlM Slots.step {} = some s ∧ b ∈ s.active := by
  rcases parts with cut | cut
  · obtain ⟨s,t,h,passed,_⟩ := everyPrefix good cut
    refine ⟨s,h,?_⟩
    by_cases mem : b ∈ s.active
    · exact mem
    · simp [Slots.step,mem] at passed
  · obtain ⟨s,t,h,passed,_⟩ := everyPrefix good cut
    refine ⟨s,h,?_⟩
    by_cases mem : b ∈ s.active
    · exact mem
    · simp [Slots.step,mem] at passed

theorem generations {ops : List Op} {s t : Slots}
    (ok : ops.foldlM Slots.step s = some t) :
    s.next ≤ t.next := by
  induction ops generalizing s with
  | nil => simp at ok; subst t; exact Nat.le_refl _
  | cons op tail ih =>
    obtain ⟨mid,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    apply Nat.le_trans _ (ih rest)
    cases op <;> simp [Slots.step] at h
    · rw [← h.2]; exact Nat.le_refl _
    · rw [← h.2]; exact Nat.le_succ _
    · rw [← h.2]; exact Nat.le_refl _
    · rw [← h]; exact Nat.le_refl _

theorem fresh {ops earlier later : List Op} {p : Site} {b : Binding}
    (good : complete ops = true) (cut : ops = earlier ++ .acquire p b :: later) :
    ∃ s t, earlier.foldlM Slots.step {} = some s ∧ b.slot = s.next ∧
      later.foldlM Slots.step ⟨s.next+1,b::s.active⟩ = some t ∧ b.slot < t.next := by
  obtain ⟨s,t,h,passed,_⟩ := everyPrefix good cut
  simp [Slots.step] at passed
  split at passed <;> simp at passed
  rename_i eq
  exact ⟨s,t,h,eq,passed,eq.symm ▸ generations passed⟩

theorem ready {p i r} (hit : readSource p i = some r) :
    ∃ ops, recognize p i = some ops ∧ r = runtime ops ∧
      (∀ before after, ops = before ++ after →
        ∃ s t, before.foldlM Slots.step {} = some s ∧
          after.foldlM Slots.step s = some t ∧ t.active = []) := by
  unfold readSource at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i seen good
  exact ⟨_,seen,(Option.some.inj hit).symm,fun _ _ eq => everyPrefix good eq⟩

end Production.Standard.Numbers
