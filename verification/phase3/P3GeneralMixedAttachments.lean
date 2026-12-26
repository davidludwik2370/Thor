import P3GeneralMixedPublication

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

variable {args : List Actual} {ps : List Contracts.Promise} {k : Site} {sources : List Caller.Use}

theorem matchedSource {u c} (found : sourceOf args c = some u) :
    ∃ x ∈ args, x.contract.input = c ∧ x.use = u ∧ x.linear = false ∧
      ∀ y ∈ args, y.contract.input = c → y = x := by
  unfold sourceOf at found
  split at found <;> try contradiction
  rename_i x only
  obtain ⟨_,allowed,found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  have exactly (y : Actual) : (y ∈ args ∧ y.contract.input = c) ↔ y = x := by
    simpa using (show y ∈ args.filter (fun a => a.contract.input == c) ↔ y = x by
      rw [only,List.mem_singleton])
  obtain ⟨inside,id⟩ := (exactly x).mpr rfl
  refine ⟨x,inside,id,rfl,?_,fun y given eq => (exactly y).mp ⟨given,eq⟩⟩
  simpa [guard,failure] using allowed

-- Keep the clause order. Different formals may designate the same
-- actual, so uniqueness belongs to the components, not the arguments.
theorem sourceArgument (selected : attachment args ps k = some (.view k sources)) :
    ∃ r cs, ps = [r] ∧ r.origin = .view cs ∧ cs ≠ [] ∧ cs.Nodup ∧
      cs.length = sources.length ∧
      ∀ i : Nat, cs[i]?.bind (sourceOf args) = sources[i]? := by
  unfold attachment at selected
  split at selected <;> try contradiction
  rename_i r
  split at selected
  · cases selected
  · rename_i cs what
    obtain ⟨_,ok,selected⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨_,mapped,selected⟩ := Option.bind_eq_some_iff.mp selected
    cases selected
    have guardOK : cs ≠ [] ∧ cs.Nodup := by simpa [guard,failure] using ok
    exact ⟨r,cs,rfl,what,guardOK.1,guardOK.2,Origins.position mapped⟩

theorem ownerPromise (selected : attachment args ps k = some (.owner k)) :
    ∃ r, ps = [r] ∧ r.origin = .owned := by
  unfold attachment at selected
  split at selected <;> try contradiction
  rename_i r
  split at selected
  · exact ⟨r,rfl,by assumption⟩
  · obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.mp selected
    cases selected

-- Every member of the published list, including a source the callee
-- did not choose, comes from its unique declared component.
theorem coversSources (selected : attachment args ps k = some (.view k sources))
    {u} (mem : u ∈ sources) :
    ∃ r cs, ps = [r] ∧ r.origin = .view cs ∧
      ∃ x ∈ args, x.contract.input ∈ cs ∧ x.use = u ∧ x.linear = false := by
  obtain ⟨r,cs,eq,orig,_,_,_,each⟩ := sourceArgument selected
  obtain ⟨i,atSlot⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨c,pos,one⟩ := Option.bind_eq_some_iff.mp ((each i).trans atSlot)
  obtain ⟨x,inside,rfl,same,mode,_⟩ := matchedSource one
  exact ⟨r,cs,eq,orig,x,inside,List.mem_of_getElem? pos,same,mode⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
