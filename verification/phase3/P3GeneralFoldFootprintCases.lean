import P3GeneralFoldFootprint
import P3GeneralFoldRouteCases

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

-- The direct callee and a callback may be two specializations of one
-- source declaration. Merely mentioning a callback introduces no edge.
def instanceAt (n : Nat) : Callee := (point 20,[("N",number n)])

def sampleBody : Resolved.Tree Resolved.Core.Item Primitive :=
  .ensure
    (.conditional (.name (point 2,[]))
      (.direct (point 3) (instanceAt 1) [.primitive (point 4) (.core .localArray) []])
      (.callback (point 5) true (.literal (.callback (some (instanceAt 2))))
        [.primitive (point 6) (.core .makeView) []]))
    (.primitive (point 8) (.core .runtimeBarrier)
      [.primitive (point 9) (.core .printText) []])

theorem bothArms :
    needs primitiveUse Resolved.Core.operations.target sampleBody =
      [.invokes (instanceAt 1),.invokes (instanceAt 2),.uses .allocation,
       .uses .barrier,.uses .io] ∧
    needs primitiveUse Resolved.Core.operations.target
      (.literal (.callback (some (instanceAt 2)))) = [] := ⟨rfl,rfl⟩

theorem unresolvedCallback :
    needs primitiveUse Resolved.Core.operations.target
      (.callback (point 4) false (.name (point 7,[])) [.primitive (point 6) .randomness []]) =
        [.uses .unknownTarget,.uses .random] := rfl

theorem checkedTarget :
    needs primitiveUse Resolved.Core.operations.target
      (.callback (point 4) true (.name (point 7,[])) [.primitive (point 6) .randomness []]) =
        [.through (point 4),.uses .random] ∧
    activeKeys ⟨.call (instanceAt 1) (point 4) [],[.caller],1⟩ [instanceAt 0] =
      [instanceAt 1,instanceAt 0] ∧
    activeKeys ⟨.finish (.ret (point 4) []),[.unwind (fun _ => Control.skip),.caller],2⟩
      [instanceAt 1,instanceAt 0] = [instanceAt 1,instanceAt 0] ∧
    activeKeys ⟨.finish (.ret (point 4) []),[.caller,.caller],2⟩
      [instanceAt 1,instanceAt 0] = [instanceAt 0] :=
  ⟨rfl,rfl,rfl,rfl⟩

-- The inner activation can dispatch a different specialization through
-- the same source site. It has no independent admission premise.
theorem nestedTarget {r : Retained} {p k root site args incoming values heap fs n log rest} {j : Callee}
    {entry : Flow.Config r.project.machine}
    (admitted : Admits p root entry) (ref : r.mentions k (.through site))
    (arrived : Active r.project entry
      (Control.config r.project heap (.call k incoming args) fs n) log rest)
    {body : Control.Body Value} (linked : r.project.table k = some body)
    (dispatch : body incoming args n = .action (.indirect site j.1 (.call j site values))) :
    r.dispatch p k j := by
  refine ⟨site,ref,entry,.inl ⟨root,admitted⟩,heap,values,.caller :: fs,n+1,log,rest,?_⟩
  let q := Control.config r.project heap (.call k incoming args) fs n
  let next := Control.config r.project heap (body incoming args n) (.caller :: fs) (n+1)
  have step : (fromEntry entry).step q none none next := by
    refine ⟨⟨none,none,none,heap,⟨body incoming args n,.caller :: fs,n+1⟩⟩,⟨0,?_⟩,rfl,rfl,rfl⟩
    change Flow.perform r.project.machine heap
      (Control.step r.project.table r.project.encode ⟨.call k incoming args,fs,n⟩ 0) = _
    simp only [Control.step,linked]
    rfl
  have reached := Active.next arrived step (by intro a h; contradiction)
  rw [← dispatch]
  rw [Option.toList_none, List.append_nil] at reached
  exact reached

-- A real dispatch in a prepared program is required even if the
-- separate table of standalone procedure entries contributes nothing.
theorem inProgram {r : Retained} {p k site heap values fs n log rest} {j : Callee}
    {entry : Flow.Config r.project.machine} {i}
    (start : Flow.enter r.project.machine i = some entry)
    (ref : r.mentions k (.through site))
    (seen : Active r.project entry
      (Control.config r.project heap (.action (.indirect site j.1 (.call j site values))) fs n)
      log (k :: rest)) :
    r.dispatch p k j :=
  ⟨site,ref,entry,.inr ⟨i,start⟩,heap,values,fs,n,log,rest,seen⟩

theorem outOfDomain {r : Retained} {i} (missing : ¬r.initial.domain i) :
    Flow.enter r.project.machine i = none := by
  cases h : Flow.enter r.project.machine i with
  | none => rfl
  | some q => exact (missing ((r.admitted i).mpr ⟨q,h⟩)).elim

-- Retirement of a compiler slot, including an array's local backing,
-- cannot suppress ordinary evaluation. A source delete is observable.
theorem privateSlots :
    coreUse .localArray = [] ∧ coreUse .retire = [] ∧
    coreUse .release = [.uses .allocation] ∧
    coreUse (.dynamic .reserve) = [.uses .allocation] ∧
    coreUse (.present [] [] (.base .int)) = [.uses .io] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem retainedPost :
    needs primitiveUse Resolved.Core.operations.target
      (.loop (point 5) (.name (point 6,[]))
        (.statementSwitch (point 7)
          [(some (.primitive (point 8) .mutableGlobal []),.ret (point 9) [])])
        (.primitive (point 10) .uncheckedForeign [])) =
      [.uses .global,.uses .uncheckedForeign] := rfl

-- A callee's allocator demand rules out optional ordinary folding even
-- in override mode. This does not forbid a scratch-backed #run.
theorem nestedDemand {r p} (ok : Summarizes r p) {h : Header} (proc : h.pureFn = false)
    {key} (call : r.mentions h.key (.invokes key))
    (callee : r.mentions key (.uses .allocation)) (debug a d) :
    Staging.schedule .override debug true .optional (work (Functions.graph p) h a) ≠ .execute d := by
  intro run
  have found : Staging.Has (r.graph p) h.key .allocation :=
    .inherits (.inl call) (.localEffect (.inl callee))
  have denied := everyDependency ok run found
  simp [Staging.allowed,proc] at denied

theorem barrierOnly {r p} (ok : Summarizes r p) {h : Header} {key}
    (call : r.mentions h.key (.invokes key)) (barrier : r.mentions key (.uses .barrier))
    {mode debug need a d}
    (run : Staging.schedule mode debug true need (work (Functions.graph p) h a) = .execute d) :
    mode = .override := by
  have found : Staging.Has (r.graph p) h.key .barrier :=
    .inherits (.inl call) (.localEffect (.inl barrier))
  exact beq_iff_eq.mp (everyDependency ok run found)

-- All selected callback bodies count, including a target selected on
-- another admissible path. Pure signatures do not waive #runtime.
theorem callbackBarrier {r p} (ok : Summarizes r p) {h : Header} {key}
    (call : r.dispatch p h.key key) (barrier : r.mentions key (.uses .barrier))
    {mode debug need a d}
    (run : Staging.schedule mode debug true need (work (Functions.graph p) h a) = .execute d) :
    mode = .override := by
  have found : Staging.Has (r.graph p) h.key .barrier :=
    .inherits (.inr call) (.localEffect (.inl barrier))
  exact beq_iff_eq.mp (everyDependency ok run found)

end Production.Standard.General.Source.Sequence.Fold


