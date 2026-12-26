import P3Availability
import P3OrdinaryTests
import P3PresentationTests

namespace Production.Standard.Installation.Tests
open PartC
open RequestTests (host)
open Reviewed.DisplayTests (normal)
set_option autoImplicit false
set_option maxHeartbeats 5000000

def grouped (args : List String) := (Argv.parse args).any standard
def simple (action : ThorShipPlan.Action) : Argv.Command := ⟨action,".",[],[],[]⟩

-- One installation precondition for every text in the calibration
-- suite. There is no special profile for the example being checked.
theorem single {s : Installation} {a b r : Attempt}
    (ok : s.tools.equipment host (Scope.profile host (simple .build)))
    (pa : a.platform = host) (pb : b.platform = host) (pr : r.platform = host)
    (fa : Schedule.Fair a.choices) (fb : Schedule.Fair b.choices) (fr : Schedule.Fair r.choices)
    (text : String) : Reviewed.OrdinaryTests.Setup s.tools a b r text :=
  ⟨(supportedTogether (c := simple .build) (d := simple .vet) rfl rfl rfl).mp ok,
    ok,(supportedTogether (c := simple .build) (d := simple .run) rfl rfl rfl).mp ok,
    pa,pb,pr,fa,fb,fr⟩

example : grouped ["check","--no-cache"] = true := by decide +kernel
example : grouped ["transpile","-collection:user=my src"] = true := by decide +kernel
example : grouped ["vet","--unverified","--diagnostic-format=json"] = true := by decide +kernel
example : grouped ["run","--","--apply","-no-bounds-check"] = true := by decide +kernel
example : grouped ["vet","--apply"] = false := by decide +kernel
example : grouped ["vet","--unverified=error"] = false := by decide +kernel
example : grouped ["build","--cache-dir","work"] = false := by decide +kernel
example : grouped ["check","--odin","other"] = false := by decide +kernel
example : grouped ["run","-no-bounds-check"] = false := by decide +kernel
example : grouped ["test"] = false := by decide +kernel
example : grouped ["publish"] = false := by decide +kernel
example : normal ["check"] = normal ["build"] := by decide +kernel
example : normal ["transpile","test.thor","-collection:dep=src"] =
    normal ["vet","--no-cache","test.thor","-collection:dep=src"] := by decide +kernel
example : normal ["check","-collection:a=src","-collection:a=other"] ≠
    normal ["transpile","-collection:a=other","-collection:a=src"] := by decide +kernel
example : normal ["check","other.thor"] ≠ normal ["transpile","test.thor"] := by decide +kernel

end Production.Standard.Installation.Tests
