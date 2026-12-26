import P3ContractFrame

namespace Production.Standard.Contracts
open PartC Calls
set_option autoImplicit false

-- A proof of derivation must end at original checked interfaces.
-- Forwarding may consult an earlier, already derived table. Each rule
-- uses a body from the actual pending set. No circular hypotheses.
inductive Derived (roots bodies : Table) : String × Spec → Prop
  | declared {item} (root : item ∈ roots) : Derived roots bodies item
  | call {table : Table} {key original result}
      (ready : ∀ item ∈ table, Derived roots bodies item)
      (source : (key,original) ∈ bodies)
      (transfer : forwarded table original = some result) :
      Derived roots bodies (key,result)

theorem derivedAtExit {roots bodies known pending : Table}
    (ready : ∀ i ∈ known, Derived roots bodies i)
    (rest : pending ⊆ bodies) {n output}
    (finished : complete known pending n = some output) :
    ∀ item ∈ output, Derived roots bodies item := by
  induction n generalizing known pending with
  | zero =>
    simp only [complete] at finished
    split at finished
    · cases finished; exact ready
    · contradiction
  | succ n ih =>
    rw [complete] at finished
    split at finished
    · cases finished; exact ready
    · let next := pending.filterMap fun (key,s) => (forwarded known s).map (key,·)
      have ok : ∀ item ∈ next ++ known, Derived roots bodies item := by
        intro item mem
        rcases List.mem_append.mp mem with here|there
        · obtain ⟨⟨key,src⟩,raw,hit⟩ := List.mem_filterMap.mp here
          obtain ⟨result,step,eq⟩ := Option.map_eq_some_iff.mp hit
          subst item
          exact .call ready (rest raw) step
        · exact ready item there
      let todo := pending.filter fun (key,_) => (next.lookup key).isNone
      have tail : todo ⊆ bodies := fun _ h => rest (List.mem_filter.mp h).1
      change (do guard (!next.isEmpty); complete (next ++ known) todo n) = some output at finished
      cases empty : next.isEmpty with
      | true =>
        simp [empty,guard] at finished
        change (none : Option Table) = some output at finished
        contradiction
      | false => exact ih ok tail (by simpa [empty,guard] using finished)

theorem grounded {roots bodies result} (ok : complete roots bodies bodies.length = some result) :
    ∀ item ∈ result, Derived roots bodies item :=
  derivedAtExit (fun _ m => .declared m) (fun _ m => m) ok

-- Inspect both direct and specialized call forms. The wrapper's code
-- stays intact and the callee really has an available summary.
theorem fromKnown {known f g} (worked : forwarded known f = some g) :
    g.func = f.func ∧ g.contract.isSome ∧ (∃ item ∈ known, item.2.contract.isSome) := by
  unfold forwarded at worked
  dsimp only at worked
  split at worked
  case' isTrue => split at worked <;> try contradiction
  all_goals
    obtain ⟨steps,_,hit⟩ := Option.bind_eq_some_iff.mp worked
    split at hit <;> try contradiction
    obtain ⟨slots,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    split at hit
  all_goals
    try
      obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨name,_,hit⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨callee,bound,hit⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨summary,annotated,hit⟩ := Option.bind_eq_some_iff.mp hit
      -- Parameter type agreement, rebind demands, rebind promises,
      -- and check complete coverage of each side.
      iterate 6
        obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
      cases hit
      obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp bound
      refine ⟨rfl,rfl,(name,callee),?_,by simp [annotated]⟩
      rw [eq]
      exact List.mem_append_right _ List.mem_cons_self
  all_goals contradiction

theorem hasOrigin {roots bodies item} (derivation : Derived roots bodies item)
    (annotated : item.2.contract.isSome) :
    ∃ original ∈ roots, original.2.contract.isSome := by
  induction derivation with
  | declared member => exact ⟨_,member,annotated⟩
  | call ready source transfer ih =>
    obtain ⟨other,found,present⟩ := (fromKnown transfer).2.2
    exact ih other found present

-- No amount of iteration can bootstrap an annotation-free cycle.
theorem anchored {roots bodies result} (done : complete roots bodies bodies.length = some result)
    {item} (found : item ∈ result) (present : item.2.contract.isSome) :
    ∃ original ∈ roots, original.2.contract.isSome :=
  hasOrigin (grounded done item found) present

end Production.Standard.Contracts
