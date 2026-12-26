import P3DefinitionCases

/- Totality of the *dependency test*, without any semantic success
   or production-compiler hypothesis. A physically finite project has
   a last import step even when it contains cycles or a failed read. -/
namespace Production.Standard.Reviewed.Coverage
open PartC Packages
set_option autoImplicit false

variable {env : Scope.Equipment} {p : Platform} {x y : Input} {i j : Origins.Prepared}

theorem eventually (entry : Scope.Entry env p x i) :
    ∃ n o, ∀ k, probe (Physical.effective x) p (canonical i) (n+k) = some o := by
  let u := canonical i
  let w := Physical.effective x
  let f := requests (context p u)
  obtain ⟨q,done⟩ := Discovery.total entry.2.1 f u.root
  obtain ⟨used,halt⟩ := Discovery.reached.mp done
  obtain ⟨n,hit⟩ := Discovery.finite used
  have ready : (q.pending.isEmpty || (ThorShipReads.run w (Physical.advance f q)).isNone) = true := by
    simpa [Discovery.Halt,w] using halt
  unfold f at hit halt ready
  unfold w at ready
  have same (k) : probe w p u (n+k) = probe w p u n := by
    simp only [probe,coreProbe,w,Discovery.stable hit halt k,hit]
  have present : (probe w p u n).isSome = true := by
    simp only [probe,Option.isSome_map,coreProbe,w,hit,ready]
    repeat' first | split | rfl
  obtain ⟨o,got⟩ := Option.isSome_iff_exists.mp present
  exact ⟨n,o,fun k => (same k).trans got⟩

theorem missing (entry : Scope.Entry env p x i) :
    ¬ Fixed env p x ↔
      ∃ n, probe (Physical.effective x) p (canonical i) n = some .remainder := by
  constructor
  · intro remains
    obtain ⟨n,o,all⟩ := eventually entry
    have answer := all 0
    have same : o = .remainder := by
      exact Classical.byContradiction fun other => remains ((exactTest entry answer).mpr other)
    exact ⟨n,by simpa [same] using answer⟩
  · rintro ⟨_,answer⟩ yes
    exact (exactTest entry answer).mp yes rfl

-- Dependency on unfinished definitions cannot disappear through a
-- change of command which keeps the physical input and reader fixed.
theorem across (pair : Same env p x y i j) : Fixed env p x ↔ Fixed env p y := by
  have same : ¬ Fixed env p x ↔ ¬ Fixed env p y := by
    rw [missing pair.first,missing pair.second,pair.disk,pair.inputs]
  exact ⟨fun h => Classical.byContradiction (fun neg => same.mpr neg h),
         fun h => Classical.byContradiction (fun neg => same.mp neg h)⟩

-- A global check of whether the remaining input can still influence
-- this language book. Quantify over raw requests, including rejections.
-- The theorem makes no claim that the selected meanings are correct.
def Independent (env : Scope.Equipment) :=
  ∀ first second, standard env first = standard env second

theorem complete :
    Independent env ↔ ∀ p x i, Scope.Entry env p x i →
      ∀ n, probe (Physical.effective x) p (canonical i) n ≠ some .remainder := by
  constructor
  · intro h p x i entry n gap
    have fixed : Fixed env p x := fun a b => by rw [h a b]
    exact (missing entry).mpr ⟨n,gap⟩ fixed
  · intro cover a b
    funext p x
    by_cases h : ∃ i, Scope.Entry env p x i
    · obtain ⟨i,e⟩ := h
      have fixed : Fixed env p x := by
        apply Classical.byContradiction
        intro need
        obtain ⟨n,answer⟩ := (missing e).mp need
        exact cover p x i e n answer
      exact fixed a b
    have absent (more : Flow.Source) : standard env more p x = none := by
      cases hit : standard env more p x with
      | none => rfl
      | some ans =>
        obtain ⟨i,e,_⟩ := (domain (env := env) (more := more) (p := p) (x := x)).mp
          (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
        exact (h ⟨_,e⟩).elim
    rw [absent,absent]

-- Changing the unbound source can even change acceptance, with no
-- difference in the supplied physical machine, flags, or program.
theorem alternative (entry : Scope.Entry env p x i) (openCase : ¬ Fixed env p x)
    (r : Flow.Runtime) (why : Cause) :
    ∃ a b, standard env a p x = some (i.settings p,.valid (Flow.runtime r [])) ∧
      standard env b p x = some (i.settings p,.invalid why []) := by
  obtain ⟨n,answer⟩ := (missing entry).mp openCase
  refine ⟨(fun _ _ => .accept r),(fun _ _ => .reject why []),?_,?_⟩ <;>
    rw [delegated entry answer] <;> rfl

open Reviewed.Tests (ask prepared)
open RequestTests (host)

-- No assumption that the workstation supports every command. Any one
-- of these ordinary profiles on the example platform suffices.
theorem stillOpen {action : ThorShipPlan.Action} (ordinary : action ∈ [.build,.run,.vet])
    (supported : env host (Scope.profile host (prepared Tests.fraction action).command)) :
    ¬ Independent env := by
  have entry := Tests.mains ordinary (s := Tests.fraction) (by simp)
  obtain ⟨n,hit⟩ := (missing entry).mp (Tests.openRule ordinary)
  have admitted : Scope.Entry env host (ask Tests.fraction action)
      (prepared Tests.fraction action) :=
    ⟨entry.1,entry.2.1,entry.2.2.1,supported⟩
  exact fun closed => complete.mp closed _ _ _ admitted n hit

example : ¬ Independent Tests.installed :=
  stillOpen (action := .vet) (by simp) trivial

end Production.Standard.Reviewed.Coverage
