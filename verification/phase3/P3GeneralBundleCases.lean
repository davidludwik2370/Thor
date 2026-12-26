import P3GeneralBundleProgram
import P3GeneralMixedPublicationCases
import P3GeneralFieldCases

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed.Packs.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option synthInstance.maxSize 512

def group : Files := [("main.thor",include_str "fixtures/contract-product-group/main.thor")]

def outcomes (fs : Files) : Option (List (Flow.Answer × Nat)) := do
  let g ← decode host (input fs .build)
  let rs ← report g.runtime 500
  return rs.map fun r => (r.trace.answer,r.outstanding.length)

-- The contract names the owner before the view. Declaration order
-- still binds the view first. The success branch takes the owner,
-- and on refusal the caller has to release it.
theorem results : outcomes group =
    some [(printed ["2","31"],0),(printed ["2","31","47"],0)] := by
  decide +kernel

theorem incompatible :
    (decode host (input (fieldChange group "p, s :=" "p, p :=") .build)).isNone ∧
    (decode host (input (fieldChange group "p, s :=" "p :=") .build)).isNone ∧
    (decode host (input (fieldChange group "delete(a)" "delete(p)") .build)).isNone ∧
    (decode host (input (fieldChange group "delete(a)"
      "delete(a); fmt.println(p[0])") .build)).isNone := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem refusalDebt :
    ((outcomes (fieldChange group "delete(s)" "")).map
      (fun rs => rs.map (fun r => r.2 != 0))) = some [true,false] := by
  decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Packs.Tests
