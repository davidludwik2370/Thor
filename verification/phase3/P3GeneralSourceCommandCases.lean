import P3GeneralSourceCommands
import P3GeneralSourceTimingCases

namespace Production.Standard.General.Source.Raw.Tests.CommandCases
open PartC
open RequestTests (host)
open AuditCases (two)
open Reviewed.Tests (installed ask prepared)
open Reference.Tests (store byteValues)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

-- Change the command, retaining its own settings on the outside.
theorem admitted (act : ThorShipPlan.Action) (mem : act ∈ [.build,.run,.vet]) :
    Scope.Entry installed host (ask two act) (prepared two act) := by
  refine ⟨?_,store (byteValues _) _,by simp [prepared,Reference.Tests.selected],trivial⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> decide +kernel

theorem sameAssessment :
    (Commands.read host (ask two .build)).map Prod.snd =
      (Commands.read host (ask two .run)).map Prod.snd ∧
    (Commands.read host (ask two .run)).map Prod.snd =
      (Commands.read host (ask two .vet)).map Prod.snd :=
  ⟨Commands.shared (admitted .build (by decide)) (admitted .run (by decide)) ⟨rfl,rfl,rfl⟩ rfl,
   Commands.shared (admitted .run (by decide)) (admitted .vet (by decide)) ⟨rfl,rfl,rfl⟩ rfl⟩

theorem settings :
    ((prepared two .build).settings host).command = "build" ∧
    ((prepared two .run).settings host).command = "run" ∧
    ((prepared two .vet).settings host).command = "vet" := ⟨rfl,rfl,rfl⟩

theorem timedResult {d k z} (observed : Compile.trial host AuditCases.timed d k = some z) :
    Commands.read host AuditCases.timed =
      some (AuditCases.input.settings host,.decided z.decision) :=
  (Commands.finite AuditCases.entered _).mpr ⟨d,k,z,observed,rfl⟩

theorem openCase :
    Commands.read host AuditCases.object = some (AuditCases.objInput.settings host,.missing) :=
  (Commands.missing AuditCases.objEntry).mpr
    (Audit.nativeMissing AuditCases.objEntry (by decide +kernel))

-- The outcome of the host job, including malformed replies, decides
-- whether its continuation is reachable. Neither fuel nor a compiler
-- response appears in these equations.
open AuditCases (hole looping blocked)
theorem failure :
    Commands.outcome (hole []) [] =
      .decided (Flow.badJob AuditCases.site (.returned [])) := by
  have done : (AuditCases.one []).result = some ⟨[],.returned [],Literal.initial⟩ :=
    Host.Process.finished.mpr ⟨1,rfl⟩
  simp [hole,Commands.outcome,done,Host.answer]

theorem unopened :
    Commands.outcome blocked [] = .diverges ∧
    Commands.outcome (Deadline.monitor Timing.fast.budget 5 0 blocked) [] =
      .decided (.invalid (Deadline.expired AuditCases.site) []) := by
  have endless : Host.Process.Continues looping := ⟨fun _ => (),rfl,fun _ => ⟨none,rfl⟩⟩
  have stopped := (Host.Process.diverges _).mpr endless
  have cut : looping.eval (Timing.fast.budget (Deadline.slot 0 5)) 0 looping.initial = none := by
    cases h : looping.eval (Timing.fast.budget (Deadline.slot 0 5)) 0 looping.initial with
    | none => rfl
    | some z =>
      have eq := Host.Process.finished.mpr ⟨_,h⟩
      rw [stopped] at eq
      contradiction
  simp [blocked,Commands.outcome,stopped,Deadline.monitor,cut,Compile.Sample.decision]

theorem reachable (v : Value) : Commands.outcome (hole [v]) [] = .missing := by
  have done : (AuditCases.one [v]).result = some ⟨[],.returned [v],Literal.initial⟩ :=
    Host.Process.finished.mpr ⟨1,rfl⟩
  simp [hole,Commands.outcome,done,Host.answer]

end Production.Standard.General.Source.Raw.Tests.CommandCases
