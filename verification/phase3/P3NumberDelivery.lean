import P3NumberCases
import P3NumberProofs
import P3HostTrace

namespace Production.Standard.Numbers
open PartC Reviewed Reviewed.Coverage
set_option autoImplicit false

variable {p : Platform} {x : Input} {i : Origins.Prepared} {n : Nat} {ops : List Op}

-- The same source decision drives all three ordinary commands. An
-- abbreviated memory trace is never used to infer a successful vet.
def Recognized (p : Platform) (i : Origins.Prepared) (ops : List Op) :=
  Workers.recognize p i = none ∧ recognize p i = some ops ∧ complete ops = true

theorem selected {env} (entry : Scope.Entry env p x i)
    (earlier : coreProbe (Physical.effective x) p (canonical i) n = some .remainder)
    (read : Recognized p (canonical i) ops) (more : Flow.Source) :
    standard env more p x = some (i.settings p,.valid (Flow.runtime (runtime ops) [])) := by
  have which := coreChecked earlier
  simp only [determined,↓reduceIte] at which
  rw [atEntry entry,which more]
  simp only [Workers.extend,read.1,extend,readSource,read.2.1,read.2.2,
    ↓reduceIte,Flow.resolve,Option.map_some]

theorem products {s : Provision.System} {a ab ar : Attempt} {y z j k c bc rc}
    (proof : Primary.Tasks s.tools)
    (earlier : coreProbe (Physical.effective x) a.platform (canonical i) n = some .remainder)
    (read : Recognized a.platform (canonical i) ops)
    (fv : Schedule.Fair a.choices) (fb : Schedule.Fair ab.choices) (fr : Schedule.Fair ar.choices)
    (bp : ab.platform = a.platform) (rp : ar.platform = a.platform)
    (build : Same s.direct.equipment a.platform x y i j)
    (run : Same s.direct.equipment a.platform x z i k)
    (v : Client.Request x c .vet) (b : Client.Request y bc .build) (r : Client.Request z rc .run) :
    Products s.direct a ab ar x y z rc (Flow.runtime (runtime ops) []) :=
  Primary.joint (decision := .valid (Flow.runtime (runtime ops) []))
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
  obtain ⟨loaded,depth,other,read,done,_⟩ := Tests.numbers e
  apply selected (n := 1) (Packages.Calibration.entry loaded ordinary available)
  · have same : Physical.effective (ask (Tests.file e) a) =
        Packages.Calibration.store (Tests.file e) := by funext q; cases q <;> rfl
    rw [same]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ordinary
    rcases ordinary with rfl | rfl | rfl <;> exact depth
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ordinary
    rcases ordinary with rfl | rfl | rfl <;> exact ⟨other,read,done⟩

end Production.Standard.Numbers
