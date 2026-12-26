import P3MapDelivery
import P3MapLocal
import P3PackageCases

namespace Production.Standard.Packages.Parallel
open PartC Flow
open Calls.Mapping (machine checked)
open Packages.Tests (substitute)
open Reviewed.Tests (ask)
open Reviewed.OrdinaryTests (Setup both)
set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

def singleWorker := substitute order "workers=2" "workers=1"
def oneJob := substitute named "jobs=a" "jobs=a[1:2]"
def emptyJobs := substitute named "jobs=a" "jobs=a[:0]"

def certify (text : String) (jobs steps : Nat) : Bool :=
  (ready text jobs).any fun g => checked steps (start g.code)

theorem localCases : certify oneJob 240 600 ∧ certify singleWorker 240 600 ∧
    certify emptyJobs 240 600 ∧ certify negative 240 600 := by decide +kernel

-- Exhaustion, a feasible remote interleaving and a stale local read
-- all prevent this sufficient check from certifying the source.
theorem declined : certify singleWorker 240 5 = false ∧ certify order 240 600 = false ∧
    certify stale 240 600 = false := by decide +kernel

theorem sound {text : String} {jobs steps : Nat} (valid : certify text jobs steps) :
    ∃ g, ready text jobs = some g ∧ Vetting.Safe (meaning g).memory := by
  unfold certify at valid
  cases hit : ready text jobs with
  | none => simp [hit] at valid
  | some g =>
    rw [hit] at valid
    change checked steps (start g.code) = true at valid
    obtain ⟨_,main,on,_⟩ := selected hit
    refine ⟨g,rfl,?_⟩
    unfold meaning runtime Program.prepared Calls.Mapping.runtime
    simp only [on,ite_true]
    apply Calls.Mapping.invariantLocal (fs := g.code)
    · exact ⟨_,[],[],emptyInput,begins main⟩
    · rintro q ⟨args,stdin,_,h⟩
      have startAt : enter (machine g.code) (initial args stdin) =
          some (outside stdin (start g.code)) := by
        obtain ⟨f,found⟩ := Option.isSome_iff_exists.mp main
        simp only [enter,initial,machine,Calls.enter,found,start,Calls.Tests.start,Option.getD,Option.map]
        rfl
      cases Option.some.inj (startAt.symm.trans h)
      exact ⟨steps,by rw [Calls.Mapping.unchanged]; exact valid⟩

theorem safeCommands {t : Tools} {a ab ar : Attempt} {text jobs steps}
    (proof : Primary.Tasks t) (ok : Setup t a ab ar text) (valid : certify text jobs steps) :
    ∃ b, both t a ab ar text b ∧ Vetting.Safe b.memory ∧
      ∃ y log r, Client.Exit t.processor a (ask text .vet) (.done y) log 0 ∧
        log.reports = [r] ∧ r.verdict ≠ .unsafeCode := by
  obtain ⟨g,hit,safe⟩ := sound valid
  have delivered := ordinary proof ok hit
  refine ⟨_,delivered,safe,?_⟩
  obtain ⟨y,log,n,r,_,_,_,_,_,_,exit,shown,law,_⟩ := delivered
  have good : n = 0 ∧ r.verdict ≠ .unsafeCode := by
    cases h : r.verdict <;> rw [Vetting.Sound,h] at law
    · exact ⟨law.1,by decide⟩
    · exact False.elim (Vetting.incompatible safe law.2)
    · exact ⟨law.1,by decide⟩
  rw [good.1] at exit
  exact ⟨y,log,r,exit,shown,good.2⟩

end Production.Standard.Packages.Parallel
