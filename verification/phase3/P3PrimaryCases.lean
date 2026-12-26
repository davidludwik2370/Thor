import P3Primary
import P3CallTests

namespace Production.Standard.Primary.Cases
open PartC Reviewed Blocks Blocks.Tests
open Reviewed.Tests (ask prepared)
open Calls.Tests (supports)
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {t : Tools} {a ab ar : Attempt} {text : String}

-- The platform and the three independent attempts are supplied. Legal
-- CLI words, file structure, language decision and errors are derived.
structure Available (t : Tools) (a ab ar : Attempt) (text : String) : Prop where
  vet : supports t text .vet
  build : supports t text .build
  run : supports t text .run
  hostVet : a.platform = host
  hostBuild : ab.platform = host
  hostRun : ar.platform = host
  vf : Schedule.Fair a.choices
  bf : Schedule.Fair ab.choices
  rf : Schedule.Fair ar.choices

theorem present {act script}
    (demo : Parsed Reviewed.Tests.installed host (ask text act) (prepared text act) script)
    (available : supports t text act) :
    Parsed t.equipment host (ask text act) (prepared text act) script :=
  ⟨⟨demo.entry.1,demo.entry.2.1,demo.entry.2.2.1,available⟩,demo.other,demo.body⟩

theorem exercise {script : Script} {decision}
    (core : Settled t) (ok : Available t a ab ar text)
    (parsed : ∀ act, member act →
      Parsed Reviewed.Tests.installed host (ask text act) (prepared text act) script)
    (known : Parsed t.equipment host (ask text .vet) (prepared text .vet) script →
      ∀ more, standard t.equipment more host (ask text .vet) =
        some ((prepared text .vet).settings host,decision)) :
    match decision with
    | .valid b => Products t a ab ar (ask text .vet) (ask text .build) (ask text .run)
        (prepared text .run).command b
    | .invalid reason rest =>
        Denial t a (ask text .vet) (reason::rest) ∧ Denial t ab (ask text .build) (reason::rest) ∧
          Denial t ar (ask text .run) (reason::rest) := by
  have v := present (parsed .vet (by simp [member])) ok.vet
  have b := present (parsed .build (by simp [member])) ok.build
  have r := present (parsed .run (by simp [member])) ok.run
  have vb : Same t.equipment host (ask text .vet) (ask text .build)
      (prepared text .vet) (prepared text .build) := ⟨v.entry,b.entry,rfl,rfl⟩
  have vr : Same t.equipment host (ask text .vet) (ask text .run)
      (prepared text .vet) (prepared text .run) := ⟨v.entry,r.entry,rfl,rfl⟩
  have src := known v
  rw [← ok.hostVet] at src vb vr
  have outcome := joint (c := (prepared text .vet).command) (buildCmd := (prepared text .build).command)
    (runCmd := (prepared text .run).command) (ab := ab) (ar := ar) core src ok.vf (ok.hostBuild.trans ok.hostVet.symm)
    (ok.hostRun.trans ok.hostVet.symm) ok.bf ok.rf vb vr ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  cases decision <;> exact outcome

theorem good (core : Settled t) (ok : Available t a ab ar source) :
    Products t a ab ar (ask source .vet) (ask source .build) (ask source .run)
      (prepared source .run).command (Flow.runtime (Blocks.run safeScript) []) :=
  exercise (decision := .valid (Flow.runtime (Blocks.run safeScript) [])) core ok
    (fun _ member => Reviewed.Tests.recognized safeRead (by simp) member)
    (fun p => accepted p valid.1)

theorem lockedWrite (core : Settled t) (ok : Available t a ab ar locked) :
    Denial t a (ask locked .vet) [mistake] ∧ Denial t ab (ask locked .build) [mistake] ∧
    Denial t ar (ask locked .run) [mistake] :=
  exercise (decision := .invalid mistake []) core ok
    (fun _ member => Reviewed.Tests.recognized immutableRead (by simp) member)
    (fun p => rejected p invalid)

-- No compiler exit, trace, platform-wide correctness or edit law is a premise.
theorem noFalseSafe (core : Settled t) (platform : a.platform = host)
    (fair : Schedule.Fair a.choices) (ready : supports t stale .vet) :
    ∃ y log n r, Client.Exit t.processor a (ask stale .vet) (.done y) log n ∧
      log.sourceWrites = [] ∧ log.reports = [r] ∧ r.verdict ≠ .safe := by
  have parsed := present (Reviewed.Tests.recognized staleRead (by simp) (by simp)) ready
  have src := accepted parsed valid.2
  rw [← platform] at src
  have cmd : Client.Request (ask stale .vet) (prepared stale .vet).command .vet := ⟨rfl,rfl,rfl⟩
  have duty := core a _ _ _ _ fair src ⟨cmd.1,cmd.2.1,rfl⟩ (by simp [member,cmd.2.2])
  obtain ⟨y,_,log,n,_,_,_,exit,_,_,_,_,r,shown,sound,_⟩ := vet duty cmd
  refine ⟨y,log,n,r,exit,duty.2 _ _ _ exit,shown,?_⟩
  intro yes
  rw [Vetting.Sound,yes] at sound
  exact Vetting.incompatible sound.2.2.2 unsafeRead

-- Every ordinary command still needs the floating-point rule. Merely
-- demanding the duty for all possible replacements is inconsistent.
theorem fractionGap {act} (included : member act)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (ready : supports t Coverage.Tests.fraction act) :
    ¬∀ extra, At (standard t.equipment extra) t a (ask Coverage.Tests.fraction act)
      (prepared Coverage.Tests.fraction act).command := by
  have sample := Coverage.Tests.mains included (s := Coverage.Tests.fraction) (by simp)
  obtain ⟨n,hit⟩ := (Coverage.missing sample).mp (Coverage.Tests.openRule included)
  have entry : Scope.Entry t.equipment host (ask Coverage.Tests.fraction act)
      (prepared Coverage.Tests.fraction act) :=
    ⟨sample.1,sample.2.1,sample.2.2.1,ready⟩
  have gap := (Coverage.missing entry).mpr ⟨n,hit⟩
  rw [← platform] at entry gap
  apply incompatible entry gap fair _ included
  simp only [member,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

end Production.Standard.Primary.Cases
