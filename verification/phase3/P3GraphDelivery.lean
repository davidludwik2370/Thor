import P3GraphCases
import P3ArenaDelivery

/- Derive results on the caller's ordinary invocation. No assumed
   compiler status, executable, vet verdict or successful lookup. -/
namespace Production.Standard.Graph.Delivery
open PartC Reviewed Provision Installation.Floor
open ThorFrontResolve (spelling)
open Arena.Delivery (ask parsed together)
open Graph.Tests
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 10000000

variable {s : System} {a ab ar : Attempt}

theorem cycleCommands (proof : Primary.Tasks s.tools) (ready : Regular s a.platform)
    (bp : ab.platform = a.platform) (rp : ar.platform = a.platform)
    (fv : Schedule.Fair a.choices) (fb : Schedule.Fair ab.choices) (fr : Schedule.Fair ar.choices) :
    Products s.direct a ab ar (ask a.platform cycle .vet)
      (ask a.platform cycle .build) (ask a.platform cycle .run) (cmd .run)
      (Flow.runtime (Blocks.run (good (win a.platform))) []) :=
  together (text := cycle) proof ready bp rp fv fb fr (cycleRead _)
    (by decide +kernel) (valid _).1

-- Check all outcomes on each executable, not just one agreeing execution.
def Prints (s : System) (a : Attempt) (y : Target) (image : Native.Binary) :=
    (∃ out, s.direct.processor.execute a.platform image (Flow.initial [] []) out) ∧
    ∀ out, s.direct.processor.execute a.platform image (Flow.initial [] []) out →
      backMap y out = .finite Graph.Tests.output (.returned []) (Blocks.Tests.initialHeap []).shared

theorem outputs (proof : Primary.Tasks s.tools) (ready : Regular s a.platform)
    (bp : ab.platform = a.platform) (rp : ar.platform = a.platform)
    (fv : Schedule.Fair a.choices) (fb : Schedule.Fair ab.choices) (fr : Schedule.Fair ar.choices) :
    ∃ bv bl image rv rl child,
      Client.Exit s.direct.processor ab (ask a.platform cycle .build) (.done bv) bl 0 ∧
      bl.published = [image] ∧ Prints s ab bv image ∧
      Client.Exit s.direct.processor ar (ask a.platform cycle .run) (.done rv) rl 0 ∧
      rl.children = [child] ∧ Prints s ar rv child.image := by
  obtain ⟨_,_,_,_,bv,bl,image,rv,rl,child,_,_,_,_,left,imageHit,_,right,spawn,_,_,_,_,_,built,run⟩ :=
    cycleCommands proof ready bp rp fv fb fr
  exact ⟨bv,bl,image,rv,rl,child,left,imageHit,
      ⟨built.runs,fun o yes => onlyOutput _ (built.all o yes).1⟩,right,spawn,
      ⟨run.runs,fun o yes => onlyOutput _ (run.all o yes).1⟩⟩

-- With a stale alias, an inconclusive verdict remains permitted.
theorem expiredVerdict (proof : Primary.Tasks s.tools) (ready : Regular s a.platform)
    (fair : Schedule.Fair a.choices) :
    ∃ y log n r, Client.Exit s.direct.processor a (ask a.platform expired .vet) (.done y) log n ∧
      log.sourceWrites = [] ∧ log.reports = [r] ∧ r.verdict ≠ .safe := by
  have member : Primary.member .vet := by simp [Primary.member]
  have test := parsed (text := expired) ready member (expiredRead _) (by decide +kernel)
  have fixed := accepted test (valid _).2
  have req := ordinary (p := a.platform) member (spelling expired)
  have duty := (Primary.exactTasks.mp (unmonitored proof)).vet a _ _ _ _ fair fixed req
  obtain ⟨y,_,log,n,_,_,_,exit,_,_,_,_,r,shown,sound,_⟩ := Primary.vet duty req
  refine ⟨y,log,n,r,exit,duty.2 _ _ _ exit,shown,?_⟩
  intro safe
  rw [Vetting.Sound,safe] at sound
  exact cannotValidate _ sound.2.2.2

end Production.Standard.Graph.Delivery
