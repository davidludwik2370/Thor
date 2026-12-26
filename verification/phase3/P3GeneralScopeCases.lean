import P3GeneralScopes
import P3Stops
import P3PackageCases

namespace Production.Standard.Packages.GeneralScopes
open PartC Flow Calibration
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def raw := include_str "fixtures/shadow-slot/main.thor"
def output (xs : List Int) := xs.map (fun i => Blocks.newline (BitVec.ofInt 64 i))
def fixed := Tests.substitute raw "x :=" "x :>"

-- A nested declaration reads the outer name in its initializer.
-- Ordinary and simultaneous assignments both name the new slot.
theorem success : trial raw 80 400 = some (output [103,13,2]) := by decide +kernel
theorem skip : trial (Tests.substitute raw "shadow(2)" "shadow(0)") 80 400 =
    some (output [0]) := by decide +kernel

-- Keep the two independent sites in order. Both must point to the
-- declaration in the inner block, even though the names are identical.
theorem immutable : (visit fixed).map (fun s => s.code.flatMap (fun f => f.2.errors)) =
    some [⟨"check","binding-immutable",("/p/main.thor",106,107),[("/p/main.thor",87,88)]⟩,
          ⟨"check","binding-immutable",("/p/main.thor",141,142),[("/p/main.thor",87,88)]⟩] := by
  decide +kernel

theorem commands : ∃ g, Accepted raw (output [103,13,2]) 400 g ∧
    Vetting.Safe (memory g.runtime.machine) := by
  obtain ⟨g,proof⟩ := full success
  exact ⟨g,proof,proof.safe⟩

end Production.Standard.Packages.GeneralScopes
