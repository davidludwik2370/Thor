import P3ValueHashCases

namespace Production.Standard.ValueHash
open PartC Reviewed Reviewed.Coverage
set_option autoImplicit false

variable {p : Platform} {x : Input} {i : Origins.Prepared} {n : Nat} {lines : Lines}

theorem selected {env} (entry : Scope.Entry env p x i)
    (old : probe (Physical.effective x) p (canonical i) n = some .remainder)
    (seen : recognize p (canonical i) = some lines) (more : Flow.Source) :
    standard env (Extension.finish more) p x =
      some (i.settings p,.valid (Flow.runtime (run lines) [])) := by
  have found : Extension.active p (canonical i) = some (.accept (run lines)) := by
    simp [Extension.active,read,seen]
  rw [Extension.finish,Extension.selected entry old found]
  rfl

theorem products {s : Provision.System} {a ab ar : Attempt} {y z j k c bc rc}
    (proof : Extension.Tasks Extension.active s.tools)
    (old : probe (Physical.effective x) a.platform (canonical i) n = some .remainder)
    (seen : recognize a.platform (canonical i) = some lines)
    (fv : Schedule.Fair a.choices) (fb : Schedule.Fair ab.choices) (fr : Schedule.Fair ar.choices)
    (bp : ab.platform = a.platform) (rp : ar.platform = a.platform)
    (build : Same s.direct.equipment a.platform x y i j)
    (launch : Same s.direct.equipment a.platform x z i k)
    (v : Client.Request x c .vet) (b : Client.Request y bc .build) (r : Client.Request z rc .run) :
    Products s.direct a ab ar x y z rc (Flow.runtime (run lines) []) :=
  Extension.joint (decision := .valid (Flow.runtime (run lines) []))
    (Extension.unmonitored (s := s) proof) (selected build.first old seen) fv bp rp fb fr
    build launch v b r

open RequestTests (host)
open Reviewed.Tests (prepared ask)

theorem ordinaryExample (e : Tests.Example) (env : Scope.Equipment) (more : Flow.Source)
    {a : ThorShipPlan.Action} (ordinary : a ∈ [.build,.run,.vet])
    (available : env host (Scope.profile host (prepared (Tests.file e) a).command)) :
    standard env (Extension.finish more) host (ask (Tests.file e) a) =
      some ((prepared (Tests.file e) a).settings host,
        .valid (Flow.runtime (run (Tests.program e)) [])) := by
  obtain ⟨loaded,depth,seen,_⟩ := Tests.examples e
  apply selected (n := 1) (Packages.Calibration.entry loaded ordinary available)
  · have same : Physical.effective (ask (Tests.file e) a) =
        Packages.Calibration.store (Tests.file e) := by funext q; cases q <;> rfl
    rw [same]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ordinary
    rcases ordinary with rfl | rfl | rfl <;> exact depth
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ordinary
    rcases ordinary with rfl | rfl | rfl <;> exact seen

end Production.Standard.ValueHash
