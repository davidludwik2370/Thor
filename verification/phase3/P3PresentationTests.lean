import P3Presentation
import P3SameProjectTests

namespace Production.Standard.Reviewed.DisplayTests
open PartC Tests Blocks.Tests
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

def details := ["vet","--diagnostic-format=json","--unverified","--no-cache"]
def command : Argv.Command :=
  ⟨.vet,".",[⟨"--diagnostic-format",some "json"⟩,⟨"--unverified",none⟩,⟨"--no-cache",none⟩],[],[]⟩

theorem changed (s : String) : Variant installed host (prepared s .build) details command :=
  ⟨by decide +kernel,⟨by simp [prepared,Reference.Tests.selected],rfl,rfl⟩,
    ⟨by simp [command],rfl,rfl⟩,rfl,rfl,trivial⟩

theorem live (more : Flow.Source) :
    standard installed more host {(ask source .build) with argv := details} =
      some (({(prepared source .build) with command := command} : Origins.Prepared).settings host,
        .valid (Flow.runtime (Blocks.run safeScript) [])) :=
  transfer ((changed source).same (recognized safeRead (by simp) (by simp)).entry)
    (scopes more (by simp))

theorem staleReport (more : Flow.Source) :
    standard installed more host {(ask stale .build) with argv := details} =
      some (({(prepared stale .build) with command := command} : Origins.Prepared).settings host,
        .valid (Flow.runtime (Blocks.run unsafeScript) [])) :=
  transfer ((changed stale).same (recognized staleRead (by simp) (by simp)).entry)
    (retired more (by simp))

theorem originalError (more : Flow.Source) :
    standard installed more host {(ask locked .build) with argv := details} =
      some (({(prepared locked .build) with command := command} : Origins.Prepared).settings host,
        .invalid mistake []) :=
  transfer ((changed locked).same (recognized immutableRead (by simp) (by simp)).entry)
    (refused more (by simp))

def ordinary (args : List String) := (Argv.parse args).any Client.ordinary
def normal (args : List String) : Option Origins.Prepared := do
  let c ← Argv.parse args
  return canonical {(prepared "" .build) with command := c}

example : ordinary details = true := by decide +kernel
example : normal details = normal ["run","--cache-dir","cache path","--","--unverified=error"] :=
  by decide +kernel
example : normal ["vet","--unverified=show","--diagnostic-format","json"] =
    normal ["build","-json-errors","--no-cache"] := by decide +kernel
example : normal ["vet","--unverified=summary","-collection:user=src"] =
    normal ["run","-collection:user=src"] := by decide +kernel
example : normal ["vet","--unverified=summary","-collection:user=src"] ≠
    normal ["run","-collection:user=other"] := by decide +kernel
example : ordinary ["vet","--unverified=error"] = false := by decide +kernel
example : ordinary ["vet","--unverified=maybe"] = false := by decide +kernel
example : ordinary ["build","--unverified"] = false := by decide +kernel
example : ordinary ["run","--unverified=summary"] = false := by decide +kernel
example : ordinary ["vet","--diagnostic-format","html"] = false := by decide +kernel
example : normal ["vet","--apply"] ≠ normal details := by decide +kernel
example : normal ["vet","--unverified=error"] ≠ normal details := by decide +kernel
example : normal ["vet","--odin","other"] ≠ normal details := by decide +kernel
example : normal ["vet","--no-cache","-no-bounds-check"] ≠ normal details := by decide +kernel
example : normal ["vet","--no-cache","--odin-compatible"] ≠ normal details := by decide +kernel

end Production.Standard.Reviewed.DisplayTests
