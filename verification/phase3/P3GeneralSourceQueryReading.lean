import P3GeneralPlacement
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

namespace QueryPlacement
open ThorFrontParse (Tree)
set_option autoImplicit false
variable {α : Type}

-- The result query consumes a grouped ordinary call. Read its resolved
-- callee from the same child table as Body.examine. A failed query
-- supplies no skipping rule. An enclosing path may include any decisions.
def resultEdge (t : Tree) (xs : Types.Children) : Option Placement.Edge := do
  let .query ← role t xs "callee" | none
  let _ ← Types.queryCall t
  return .unevaluated

theorem checkedOperand {c env t xs answer use}
    (ok : Body.examine c env t xs = some (answer,use))
    (decode cmd ctx left right form r s) (off keep : _root_.Production.Standard.General.Source.Sequence.Steps α) (next) :
    (∃ call, Types.queryCall t = some call ∧ Body.expression c env call = some use.operand) ∧
    use.typeOnly ∧ use.sinks = [] ∧
    (resultEdge t xs).bind (fun e =>
      Placement.compile decode cmd ctx (left ++ e :: right) form r s off keep next) = some off := by
  obtain ⟨head,typed,empty,call,_,_,shape,original,_⟩ := Body.examined ok
  refine ⟨⟨call,shape,original⟩,typed,empty,?_⟩
  simp only [resultEdge,head,shape,Bind.bind,Option.bind_some,Option.pure_def]
  exact Placement.skipped decode cmd ctx left right form r s off keep next

theorem noShape {t xs} (bad : Types.queryCall t = none) : resultEdge t xs = none := by
  unfold resultEdge
  cases role t xs "callee" with
  | none => rfl
  | some p => cases p <;> simp [bad]

-- Builtins use the original callee binding and grouped operands. Do not
-- grant the exception to an ordinary procedure with the same spelling.
def nativeEdge (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (t : Tree) : Option Placement.Edge := do
  guard ((header t).kind == "Call" && ((header t).wire.roles.lookup "ellipsis").isNone)
  let h ← child t "callee"
  let .inl name ← binding s a u h bs | none
  let args ← group t "args"
  guard ((["type_of","size_of","align_of"].contains name && args.length == 1) ||
    (name == "offset_of" && args.length == 2))
  return .unevaluated

theorem nativeOperand {s a u bs t h name args}
    (plain : (header t).kind = "Call") (single : (header t).wire.roles.lookup "ellipsis" = none)
    (head : child t "callee" = some h) (bound : binding s a u h bs = some (.inl name))
    (actual : group t "args" = some args)
    (arity : (["type_of","size_of","align_of"].contains name && args.length == 1) ||
      (name == "offset_of" && args.length == 2))
    (decode cmd ctx left right form r store) (off keep : _root_.Production.Standard.General.Source.Sequence.Steps α) (next) :
    (nativeEdge s a u bs t).bind (fun e =>
      Placement.compile decode cmd ctx (left ++ e :: right) form r store off keep next) = some off := by
  have hit : nativeEdge s a u bs t = some .unevaluated := by
    simp only [nativeEdge,plain,single,head,actual,bound,Bind.bind,Option.bind_some,
      beq_self_eq_true,Option.isNone_none,Bool.and_self,guard,arity]
    rfl
  rw [hit]
  exact Placement.skipped decode cmd ctx left right form r store off keep next

theorem shadowed {s a u bs t h e} (head : child t "callee" = some h)
    (bound : binding s a u h bs = some (.inr e)) : nativeEdge s a u bs t = none := by
  unfold nativeEdge
  cases g : ((header t).kind == "Call" && ((header t).wire.roles.lookup "ellipsis").isNone) <;>
    simp [guard,head,bound]

end QueryPlacement

end Production.Standard.General.Source.Raw
