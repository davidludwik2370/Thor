import P3TicketCases
import P3ArenaDelivery

/- Conditional consequences of the ordinary duties for the actual source
   bytes. A defined failed-guard trap is a permitted end of a safe run. -/
namespace Production.Standard.Tickets.Delivery
open PartC Reviewed Provision Installation.Floor
open Arena.Delivery (ask together)
open Tickets.Tests
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

variable {s : System} {a ab ar : Attempt} (c : Case)

theorem commands (proof : Primary.Tasks s.tools) (ready : Regular s a.platform)
    (bp : ab.platform = a.platform) (rp : ar.platform = a.platform)
    (fv : Schedule.Fair a.choices) (fb : Schedule.Fair ab.choices) (fr : Schedule.Fair ar.choices) :
    Products s.direct a ab ar (ask a.platform (source c) .vet)
      (ask a.platform (source c) .build) (ask a.platform (source c) .run) (cmd .run)
      (Flow.runtime (Blocks.run (script (win a.platform) c)) []) :=
  together (text := source c) proof ready bp rp fv fb fr (reads _ c)
    (distinct c) (valid _ c)

def Produces (platform : Platform) (s : System) (a : Attempt) (y : Target) (image : Native.Binary) :=
    (∃ out, s.direct.processor.execute a.platform image (Flow.initial [] []) out) ∧
    ∀ out, s.direct.processor.execute a.platform image (Flow.initial [] []) out →
      backMap y out = .finite (events c) (result (win platform) c) (Blocks.Tests.initialHeap []).shared

theorem outputs (proof : Primary.Tasks s.tools) (ready : Regular s a.platform)
    (bp : ab.platform = a.platform) (rp : ar.platform = a.platform)
    (fv : Schedule.Fair a.choices) (fb : Schedule.Fair ab.choices) (fr : Schedule.Fair ar.choices) :
    ∃ y log report bv bl image rv rl child,
      Client.Exit s.direct.processor a (ask a.platform (source c) .vet) (.done y) log 0 ∧
      log.reports = [report] ∧ report.verdict ≠ .unsafeCode ∧
      Client.Exit s.direct.processor ab (ask a.platform (source c) .build) (.done bv) bl 0 ∧
      bl.published = [image] ∧ Produces c a.platform s ab bv image ∧
      Client.Exit s.direct.processor ar (ask a.platform (source c) .run) (.done rv) rl 0 ∧
      rl.children = [child] ∧ Produces c a.platform s ar rv child.image := by
  obtain ⟨y,log,n,r,bv,bl,image,rv,rl,child,vet,shown,sound,_,left,imageHit,_,right,spawn,_,_,_,_,_,built,run⟩ :=
    commands c proof ready bp rp fv fb fr
  have good : n = 0 ∧ r.verdict ≠ .unsafeCode := by
    cases h : r.verdict <;> rw [Vetting.Sound,h] at sound
    · exact ⟨sound.1,by decide⟩
    · exact False.elim (Vetting.incompatible (safe (win a.platform) c) sound.2)
    · exact ⟨sound.1,by decide⟩
  rw [good.1] at vet
  exact ⟨y,log,r,bv,bl,image,rv,rl,child,vet,shown,good.2,left,imageHit,
      ⟨built.runs,fun o yes => onlyOutput _ _ (built.all o yes).1⟩,right,spawn,
      ⟨run.runs,fun o yes => onlyOutput _ _ (run.all o yes).1⟩⟩

end Production.Standard.Tickets.Delivery
