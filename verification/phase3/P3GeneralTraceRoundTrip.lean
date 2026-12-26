import P3GeneralTraceDuties
import P3GeneralContractCases

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
set_option autoImplicit false

open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

def examine (fs : Files) := check api requested host (input fs .build) 1600

theorem command {fs : Files} (nonempty : fs ≠ []) (all : modes.all (loaded fs)) {r : Report}
    (ok : examine fs = some r) : General.Reference.Surface.Tests.Obligations fs r.receipt.answer :=
  fromFiles (n := 1600) nonempty all (checked (api := api) (required := requested) (host := host) (req := input fs .build) (fuel := 1600) ok).2

def digest (fs : Files) : Option (Flow.Answer × Nat × Nat × Nat) := do
  let r ← examine fs
  let charges := r.receipt.events.flatMap Prod.snd
  let touches := r.receipt.events.flatMap fun x => x.1.routes
  return (r.receipt.answer,r.frames.length,charges.length,touches.length)

theorem borrowed :
    digest ct_read = some (printed ["17"],2,2,3) ∧
    digest ct_write = some (printed ["6"],3,2,3) ∧
    digest ct_alias = some (printed ["32"],3,3,3) := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
