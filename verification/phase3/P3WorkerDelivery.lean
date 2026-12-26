import P3WorkerCases
import P3WorkerHistory
import P3HostTrace

namespace Production.Standard.Workers
open PartC Reviewed Reviewed.Coverage
set_option autoImplicit false

variable {p : Platform} {x : Input} {i : Origins.Prepared} {n : Nat} {g : Program}

-- The operational result must be for a checked program even when
-- recognition has succeeded on real input bytes rather than a fixture.
theorem parsed (read : recognize p i = some g) : checked g := by
  unfold recognize at read
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp read
  split at found <;> try contradiction
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
  obtain ⟨_,_,_,_,_,_,_,ok,rfl⟩ := found
  simp [guard] at ok
  exact ok

theorem claims (read : recognize p i = some g) :
    (∀ earlier later, g.ops = earlier ++ later →
      ∃ s, earlier.foldlM Own.step Own.held = some s ∧ Valid s ∧
        later.foldlM Own.step s = some Own.gone) ∧
    ∃ before atFree, g.ops = before ++ [.free atFree] ∧
      before.foldlM Own.step Own.held = some Own.held :=
  ⟨fun _ _ parts => everyPrefix (parsed read) parts,cleanup (parsed read)⟩

theorem selected {env} (entry : Scope.Entry env p x i)
    (earlier : coreProbe (Physical.effective x) p (canonical i) n = some .remainder)
    (read : recognize p (canonical i) = some g) (more : Flow.Source) :
    standard env more p x = some (i.settings p,.valid (Flow.runtime (runtime g) [])) := by
  have which := coreChecked earlier
  simp only [determined,↓reduceIte] at which
  rw [atEntry entry,which more]
  simp only [extend,read,Flow.resolve,Option.map_some]

-- Bind each window, target, program, schedule and disposition to the
-- original request. No assumption about the verdict or matching images.
theorem products {s : Provision.System} {a ab ar : Attempt} {y z j k c bc rc}
    (proof : Primary.Tasks s.tools)
    (earlier : coreProbe (Physical.effective x) a.platform (canonical i) n = some .remainder)
    (read : recognize a.platform (canonical i) = some g)
    (fv : Schedule.Fair a.choices) (fb : Schedule.Fair ab.choices) (fr : Schedule.Fair ar.choices)
    (bp : ab.platform = a.platform) (rp : ar.platform = a.platform)
    (build : Same s.direct.equipment a.platform x y i j)
    (run : Same s.direct.equipment a.platform x z i k)
    (v : Client.Request x c .vet) (b : Client.Request y bc .build) (r : Client.Request z rc .run) :
    Products s.direct a ab ar x y z rc (Flow.runtime (runtime g) []) :=
  Primary.joint (decision := .valid (Flow.runtime (runtime g) []))
    (Provision.unmonitored (s := s) proof) (selected build.first earlier read) fv bp rp fb fr
    build run v b r

open RequestTests (host)
open Reviewed.Tests (prepared ask)

theorem ordinaryExample (e : Tests.Example) (env : Scope.Equipment) (more : Flow.Source)
    {a : ThorShipPlan.Action} (ordinary : a ∈ [.build,.run,.vet])
    (available : env host (Scope.profile host (prepared (Tests.file e) a).command)) :
    standard env more host (ask (Tests.file e) a) =
      some ((prepared (Tests.file e) a).settings host,
        .valid (Flow.runtime (runtime (Tests.program e)) [])) := by
  obtain ⟨loaded,depth,read,_⟩ := Tests.worker e
  apply selected (n := 1) (Packages.Calibration.entry loaded ordinary available)
  · have same : Physical.effective (ask (Tests.file e) a) =
        Packages.Calibration.store (Tests.file e) := by funext q; cases q <;> rfl
    rw [same]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ordinary
    rcases ordinary with rfl | rfl | rfl <;> exact depth
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ordinary
    rcases ordinary with rfl | rfl | rfl <;> exact read

end Production.Standard.Workers
