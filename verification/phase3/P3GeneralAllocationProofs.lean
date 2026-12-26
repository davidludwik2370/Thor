import P3GeneralContractProofs

namespace Production.Standard.General.Resolved.Core.Allocation
open PartC
set_option autoImplicit false

-- Membership here is exact for the *extracted graph*. Missing bodies
-- and unknown effects have explicit unresolved edges. Neither constitutes
-- evidence that a runtime allocation actually happened.
theorem defined {g : Graph} {k} (safe : Policy.noAllocation (effects g) k) :
    (g.lookup k).isSome := by
  cases h : g.lookup k with
  | some => rfl
  | none =>
    have bad : (⟨k.1,.unresolved⟩ : Policy.Operation) ∈ effects g k := by
      simp [effects,h,event]
    exact False.elim (safe _ (.direct bad (.inr (.inr rfl))))

def ContainsSafe (g : Graph) (keys : List Callee) :=
  ∀ k, Policy.noAllocation (effects g) k → k ∈ keys

theorem initial (g : Graph) : ContainsSafe g (g.map Prod.fst) := by
  intro k safe
  obtain ⟨row,member,hit⟩ := List.lookup_isSome_iff.mp (defined safe)
  exact List.mem_map.mpr ⟨row,member,(eq_of_beq hit).symm⟩

theorem step {g : Graph} {keys} (includes : ContainsSafe g keys) {k}
    (safe : Policy.noAllocation (effects g) k) : ok g keys k := by
  have known := defined safe
  unfold ok
  cases h : g.lookup k with
  | none => simp [h] at known
  | some steps =>
    apply List.all_eq_true.mpr
    intro op member
    have hit : op ∈ effects g k := by
      unfold effects
      rw [h]
      exact member
    unfold allowed
    cases a : op.action with
    | reporting | nonAllocating => rfl
    | target j => exact decide_eq_true (includes j (Policy.callee safe hit a))
    | unresolved => exact False.elim (safe _ (.direct hit (.inr (.inr a))))
    | mayAllocate => exact False.elim (safe _ (.direct hit (.inr (.inl a))))
    | allocate => exact False.elim (safe _ (.direct hit (.inl a)))

theorem preserved {g : Graph} {keys} (n : Nat) (includes : ContainsSafe g keys) :
    ContainsSafe g (prune g n keys) := by
  induction n generalizing keys with
  | zero => exact includes
  | succ n ih =>
    have keep : ContainsSafe g (keys.filter (ok g keys)) :=
      fun k safe => List.mem_filter.mpr ⟨includes k safe,step includes safe⟩
    simp only [prune]
    split
    · exact keep
    · exact ih keep

-- Every changing pass removes at least one key. Even a cycle and a
-- chain entering it need at most as many passes as there are rows.
theorem stable (g : Graph) (keys : List Callee) {n : Nat} (bound : keys.length ≤ n) :
    let live := prune g n keys
    live.all (ok g live) := by
  induction n generalizing keys with
  | zero =>
    have emp := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
    subst keys
    rfl
  | succ n ih =>
    let rest := keys.filter (ok g keys)
    have sub : rest.Sublist keys := List.filter_sublist
    simp only [prune]
    split
    · rename_i same
      have eq : rest = keys := sub.eq_of_length (eq_of_beq same)
      apply List.all_eq_true.mpr
      intro k inside
      have hit := (List.mem_filter.mp inside).2
      change ok g rest k
      exact eq.symm ▸ hit
    · rename_i diff
      have ne : rest.length ≠ keys.length := fun h => diff (beq_iff_eq.mpr h)
      have le := sub.length_le
      exact ih rest (by omega)

theorem exactGraph {g roots} : check g roots ↔
    ∀ root ∈ roots, Policy.noAllocation (effects g) root := by
  constructor
  · exact fun h _ mem => sound h mem
  intro good
  unfold check
  apply Bool.and_eq_true_iff.mpr
  refine ⟨stable g _ (by simp),List.all_eq_true.mpr ?_⟩
  intro k inside
  exact decide_eq_true (preserved g.length (initial g) k (good k inside))

theorem chargeExists {g roots} (stopped : check g roots = false) :
    ∃ k ∈ roots, ∃ path, Policy.Charge (effects g) k path := by
  apply Classical.byContradiction
  intro absent
  have passed : check g roots := exactGraph.mpr fun k member path charge =>
    absent ⟨k,member,path,charge⟩
  rw [stopped] at passed
  contradiction

theorem retirement (p : Site) (k : Callee) (env : Bindings) :
    scan env (.primitive p .retire [.name k]) = [] ∧
    scan env (.primitive p .release [.name k]) = [⟨p,.mayAllocate⟩] := by
  simp [scan,operands,event,classify]

theorem cleanup (env : Bindings) (e tail : Expr) :
    scan env (.ensure e tail) = scan env e ++ scan env tail := by rw [scan]

theorem indirect (env : Bindings) (f : Expr) (p : Site) (a : Bool) (xs : List Expr)
    (missing : resolve env f = none) :
    (⟨p,.unresolved⟩ : Policy.Operation) ∈ scan env (.callback p a f xs) := by
  simp [scan,missing,event]

end Production.Standard.General.Resolved.Core.Allocation

namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

theorem protectedKey {hs ds k} (mem : k ∈ restricted hs ds) :
    hs.any (fun row => row.2.noAlloc.isSome) := by
  unfold restricted at mem
  obtain ⟨d,_,hit⟩ := List.mem_filterMap.mp mem
  split at hit
  · rename_i incl
    obtain ⟨row,inRows,marked⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp incl)
    exact List.any_eq_true.mpr ⟨row,inRows,by split at marked <;> simp_all⟩
  · contradiction

theorem sourcePolicy {api required host input m}
    (built : project api required host input = some m) :
    ∃ hs, (table host input >>= callingConvention host.host) = some hs ∧
      files hs = some m.files ∧ ∀ k ∈ restricted hs m.files,
        Policy.noAllocation (Allocation.effects (Allocation.extract m.files)) k := by
  unfold project at built
  obtain ⟨⟨ds,root⟩,found,prepared⟩ := Option.bind_eq_some_iff.mp built
  rw [(preparedProgram prepared).1]
  obtain ⟨rows,hs,readRows,selected,parsedEq,check,_,_⟩ := Ownership.admitted found
  refine ⟨hs,Option.bind_eq_some_iff.mpr ⟨rows,readRows,selected⟩,parsedEq,?_⟩
  intro k mem
  unfold policies at check
  rw [ite_eq_left (protectedKey mem)] at check
  exact Allocation.sound check mem

-- Every retained instance of the marked source declaration is
-- protected, even when its specialization suffix differs from the
-- ordinary header's and even if main never calls the procedure.
theorem eachInstance {api required host input m}
    (built : project api required host input = some m)
    {hs} (selected : (table host input >>= callingConvention host.host) = some hs)
    {name h} (declared : (name,h) ∈ hs) (marked : h.noAlloc.isSome)
    {d : Decl} (kept : d ∈ m.files.flatten) (same : d.head.key.1 = h.head.key.1) :
    Policy.noAllocation (Allocation.effects (Allocation.extract m.files)) d.head.key := by
  obtain ⟨table,parsed,_,policy⟩ := sourcePolicy built
  have eq := Option.some.inj (parsed.symm.trans selected)
  subst table
  apply policy
  unfold restricted
  refine List.mem_filterMap.mpr ⟨d,kept,?_⟩
  simp only [same]
  apply ite_eq_left
  exact List.contains_iff_mem.mpr (List.mem_filterMap.mpr ⟨(name,h),declared,by simp [marked]⟩)

-- Run the actual allocation gate independently of the remaining
-- formation checks. This distinguishes a policy stop from a missing
-- parse, even though both leave the positive source reader open.
def policyGate (host : Platform) (input : Origins.Prepared) : Option Bool := do
  let hs ← callingConvention host.host (← table host input)
  let ds ← files hs
  return policies hs ds

theorem denied {host input} (stop : policyGate host input = some false) :
    (∀ api required, project api required host input = none) ∧
    ∃ hs ds, (table host input >>= callingConvention host.host) = some hs ∧
      files hs = some ds ∧ ∃ k ∈ restricted hs ds, ∃ path,
        Policy.Charge (Allocation.effects (Allocation.extract ds)) k path := by
  unfold policyGate at stop
  obtain ⟨rows,readRows,stop⟩ := Option.bind_eq_some_iff.mp stop
  obtain ⟨hs,selected,stop⟩ := Option.bind_eq_some_iff.mp stop
  obtain ⟨ds,parsed,out⟩ := Option.bind_eq_some_iff.mp stop
  have chosen : (table host input >>= callingConvention host.host) = some hs :=
    Option.bind_eq_some_iff.mpr ⟨rows,readRows,selected⟩
  have h : policies hs ds = false := Option.some.inj out
  unfold policies at h
  split at h
  · obtain ⟨key,inside,path,charged⟩ := Allocation.chargeExists h
    refine ⟨?_,hs,ds,chosen,parsed,key,inside,path,charged⟩
    intro api required
    cases built : project api required host input with
    | none => rfl
    | some m =>
      obtain ⟨_,same,formed,ok⟩ := sourcePolicy built
      cases Option.some.inj (same.symm.trans chosen)
      rw [← Option.some.inj (parsed.symm.trans formed)] at ok
      exact False.elim (ok key inside path charged)
  · contradiction

theorem constantStage (p : Site) (v : Item) :
    publishStage true p v = .literal v := rfl

theorem runtimeStage (p : Site) {raw} (text : (Calls.chunk (.record raw)).isSome) :
    publishStage false p (.data (.record raw)) =
      .primitive p .cloneText [.literal (.data (.record raw))] := by
  simp [publishStage,text]

end Production.Standard.General.Reference.Surface
