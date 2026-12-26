import P3ChildAccount

namespace Production.Delivery.Child
open PartC Routing
open ThorShipCall (Call)
open Output (Json)
set_option autoImplicit false

namespace Report

theorem noFix {s : Settings} {e row : Entry} (gap : e.unverified)
    (visible : s.detail ≠ .summary ∨ s.json ∨ s.collected) (emitted : present s e = some row) :
    row.hasFix = false ∧ row.certainty = some "unverified" ∧
      row.level = some (if s.detail == .error then "error" else "info") := by
  have no : (s.detail == .summary && !s.json && !s.collected) = false := by
    rcases visible with h | h | h <;> simp [h]
  simp [present,gap,no] at emitted
  subst row
  exact ⟨rfl,rfl,rfl⟩

theorem forceError (s : Settings) {e : Entry} (ordinary : e.unverified = false)
    (error : e.level = some "error") : present s e = some (normalize e) := by
  simp [present,ordinary,error]

theorem retained (seen : List Key) (xs : List Entry) (k : Key) :
    k ∈ (first seen xs).map Entry.key ↔ k ∈ xs.map Entry.key ∧ k ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [first]
  | cons e es ih =>
    rw [first]
    split
    · rename_i old
      by_cases h : k = e.key
      · subst k; simp [old,ih]
      · simp [h,ih]
    · rename_i fresh
      by_cases h : k = e.key
      · subst k; simp [fresh]
      · simp [h,ih]

theorem unique (seen : List Key) (xs : List Entry) :
    ((first seen xs).map Entry.key).Nodup := by
  induction xs generalizing seen with
  | nil => exact .nil
  | cons x xs ih =>
    rw [first]
    split
    · exact ih _
    · simp [retained,ih]

theorem reported {xs : List Entry} {e : Entry} (here : e ∈ xs)
    (ordinary : e.unverified = false) (error : e.level = some "error") (s : Settings) :
    (findings (result s xs)).errors ≠ [] := by
  have h : (normalize e).key ∈ (result s xs).map Entry.key := by
    rw [result,retained]
    exact ⟨List.mem_map.mpr ⟨_,List.mem_filterMap.mpr
      ⟨e,here,forceError s ordinary error⟩,rfl⟩,by simp⟩
  obtain ⟨x,mem,same⟩ := List.mem_map.mp h
  have level : x.level = some "error" := (congrArg Prod.fst same).trans error
  have member : x.notice ∈ (findings (result s xs)).errors :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,by simp [level]⟩,rfl⟩
  intro empty
  rw [empty] at member
  contradiction

variable {s : Services} {a : Attempt} {n : Nat} {c : Call} {b : Bundle} {r : Capture}

-- No source-pass result, warning preference or duplicate with a different
-- stage can admit an ordinary native error, even on exit status zero.
theorem accepted {j : Json} (yes : (respond s a n c b r).reply = .accepted)
    (member : j ∈ (document c r).items.getD [])
    (nativeError : (j.field "type").text = some "error") :
    (Entry.read j).unverified := by
  obtain ⟨success,_,_,clean⟩ := derived yes rfl
  cases h : (Entry.read j).unverified with
  | true => rfl
  | false =>
    exfalso
    apply reported (e := Entry.read j) (ordinary := h) (error := nativeError) _ _ clean
    apply List.mem_append_left
    unfold Services.batch collect
    simp only [success,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,ite_false]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j,member,rfl⟩)

theorem neverAccepted {j : Json} (member : j ∈ (document c r).items.getD [])
    (error : (j.field "type").text = some "error")
    (source : (j.field "stage").text ≠ some "vet") :
    (respond s a n c b r).reply ≠ .accepted := by
  intro yes
  exact source (eq_of_beq (Bool.and_eq_true_iff.mp (accepted yes member error)).1)

end Report
end Production.Delivery.Child
