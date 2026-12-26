import P3GeneralSourceDemand

namespace Production.Standard.General.Source.Raw
open Sequence.Fold
set_option autoImplicit false

-- The first mention is the provider that actually won the call.
-- This includes computed callees and specialized instances. Additional
-- obligations on its arguments may follow, but cannot replace its outputs.
theorem Types.selectedProvider {s a u t xs part uses}
    (hit : witnessed s a u t xs = some (part,uses)) :
    ∃ m : Mention, ∃ tail cb, uses = m :: tail ∧
      part = .applied m.provider.outputs cb ∧
      (∀ job, m.request = some job → job.head = m.provider) := by
  simp only [witnessed,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at hit
  obtain ⟨call,_,rfl,rfl⟩ := hit
  refine ⟨_,_,_,rfl,rfl,?_⟩
  intro job
  cases call.instantiate <;> simp <;> intro h <;> cases h <;> rfl

theorem Types.providerAnswer {s a u t xs part uses outer ty}
    (hit : witnessed s a u t xs = some (part,uses))
    (query : applyAt u outer .query [part] = some ty) :
    ∃ m ∈ uses, ∃ answer, m.provider.outputs ≠ [] ∧
      Application.query m.provider.outputs = some answer ∧ ty.ground = some answer := by
  obtain ⟨m,tail,cb,rfl,rfl,_⟩ := selectedProvider hit
  obtain ⟨_,_,_,answer,_,eq,nonempty,output,value⟩ := queryShape query
  cases eq
  exact ⟨m,List.mem_cons_self,answer,nonempty,output,value⟩

-- Marking an inner call #run can establish a typed operand, never a
-- fabricated constant. Its single result and any callback interface
-- must come from the child application. There is no execution premise.
theorem Types.markedInput {s a u bs lookup values t xs v}
    (accepted : directive s a u bs lookup values t xs true = some v) :
    ∃ call r cb, group t "args" = some [call] ∧ Operand.marker call = none ∧
      named t xs "args" = some [v] ∧ v = .applied [r] cb ∧ v.scalar = none := by
  simp only [directive,bind,Option.bind_eq_some_iff,ite_true] at accepted
  obtain ⟨_,_,_,arg,accepted⟩ := accepted
  split at accepted <;> try contradiction
  simp only [Option.bind_eq_some_iff] at accepted
  obtain ⟨_,written,accepted⟩ := accepted
  split at accepted <;> try contradiction
  simp only [Option.bind_eq_some_iff] at accepted
  obtain ⟨_,checked,accepted⟩ := accepted
  simp [guard] at checked
  split at accepted <;> try contradiction
  simp only [Option.bind_eq_some_iff] at accepted
  obtain ⟨_,_,_,_,accepted⟩ := accepted
  split at accepted <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at accepted
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := accepted
  exact ⟨_,_,_,written,checked.2,arg,rfl,rfl⟩

-- Every successful multi-result query retains the entire ordered row.
-- The field identities depend on the selected results and their indices.
-- The producer may be an overload, specialization, or computed callback.
theorem Types.queriedFields {u t a b rest cb value}
    (ok : applyAt u t .query [.applied (a::b::rest) cb] = some value) :
    let fs := Application.fields (a::b::rest)
    value.ground = some (.aggregate "struct" fs) ∧
    (fs.map Prod.fst).Nodup ∧
    fs.map Prod.snd = (a::b::rest).map Result.type := by
  obtain ⟨_,rs,_,ty,_,eq,_,formed,hit⟩ := queryShape ok
  cases eq
  simp only [Application.query,Option.some.injEq] at formed
  subst ty
  refine ⟨hit,?_,Application.positions _⟩
  simp only [applyAt,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,step⟩ := ok
  simp only [inspect,bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,labels,_⟩ := step
  simpa [guard] using labels

-- A storage refinement may choose alignment and offsets. It cannot
-- change the correspondence between names and types, even for nested
-- records. No nominal declaration or physical address is assumed.
theorem Types.rowFields {lookup fs k row}
    (ok : rowOf lookup (.aggregate "struct" fs) = some (k,row)) :
    row.columns.map (fun c => (c.name,c.type)) = fs ∧ row.layout.isSome := by
  simp only [rowOf,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨reps,_,plain⟩ := ok
  simp only [plainRow,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at plain
  obtain ⟨_,len,_,_,_,_,_,_,_,rfl⟩ := plain
  simp [guard] at len
  refine ⟨?_,rfl⟩
  apply List.ext_getElem
  · simp [len.1]
  · intro i _ _
    simp

-- Erasing any contiguous group of type-only uses preserves the whole
-- written job list, including order, multiplicity and failures. Their
-- selected implementations remain obligations in the checking graph.
theorem Body.queryBoundary {s cmd} (before after : Rows s cmd) (r : Routine s cmd)
    (left notes right : List Use) (typed : ∀ u ∈ notes, u.typeOnly = true) :
    let withNotes := { r with occurrences := left ++ notes ++ right }
    let without := { r with occurrences := left ++ right }
    Compile.written (before ++ withNotes :: after) =
      Compile.written (before ++ without :: after) ∧
    ∀ u ∈ notes, ∀ e, e ∈ u.operand.targets ∨ u.request = some e → e ∈ withNotes.required := by
  intro withNotes without
  constructor
  · have dropped : notes.filter (!·.typeOnly) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro u hu
      simp [typed u hu]
    unfold Compile.written
    simp only [List.mapM_append,List.mapM_cons,withNotes,without,Routine.uses,
      List.filter_append,dropped,List.append_nil]
    rfl
  · intro u hu e used
    apply Routine.requiresQuery _ (typed u hu) used
    simp [withNotes,hu]

end Production.Standard.General.Source.Raw
