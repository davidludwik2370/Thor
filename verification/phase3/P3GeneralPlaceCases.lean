import P3GeneralPlaces
import P3Stops
import P3PackageCases

namespace Production.Standard.Packages.GeneralPlaces
open PartC Flow Calibration
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def raw := include_str "fixtures/grouped-place/main.thor"
def output (xs : List Int) := xs.map (fun i => Blocks.newline (BitVec.ofInt 64 i))
def out := output [1,-2,6,2,1,-2,6,6,6]
def other := Tests.substitute raw "a == 6" "a == 5"
def otherOut := output [1,-2,6,2,3,-2,6,6,0]
def wrong := Tests.substitute raw "[mark(2)]" "[true]"
def trapped := Tests.substitute raw "mark(-2)] = mark(6)" "mark(-4)] = mark(6)"

-- Obtain a complete trace, including the absence of residual heap
-- storage. The unselected branch would print a different marker.
theorem success : trial raw 60 450 = some out := by decide +kernel
theorem alternate : trial other 60 450 = some otherOut := by decide +kernel
theorem typed : (visit wrong).isNone := by decide +kernel

-- If selecting the destination fails, the source location is the full
-- left side. Neither evaluation of the RHS nor ordinary cleanup runs.
theorem bounds : Stops.trap trapped 60 450 =
    some (output [1,-4],("/p/main.thor",188,204),1) := by decide +kernel

-- The same graph witnesses all three checked commands. No assumption
-- about the current compiler or a successful vet report enters here.
theorem commands : ∃ g, Accepted raw out 450 g ∧
    Vetting.Safe (memory g.runtime.machine) := by
  obtain ⟨g,proof⟩ := full success
  exact ⟨g,proof,proof.safe⟩

end Production.Standard.Packages.GeneralPlaces
