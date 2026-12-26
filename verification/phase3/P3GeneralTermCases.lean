import P3GeneralTerms
import P3GeneralControls

namespace Production.Standard.General.TermCases
open PartC Controls
set_option autoImplicit false

def here : Site := ("data.thor",10,14)
def other : Site := ("data.thor",50,54)
def data : Route := [.field here]
def lock : Authority := fun _ => some here
def own : Authority := fun _ => none

-- Overwriting one field of a by-value copy severs the old reference
-- without granting access to any other alias. A header assignment cannot
-- change the permissions attached to a sibling, even under the same lock.
theorem copies :
    lock.copy data = none ∧
    lock.copy (data ++ [.backing,.item 0]) = some here ∧
    (lock.replace data own).isNone ∧
    (lock.copy.replace data own).map (fun a => a (data ++ [.backing,.item 0])) = some none ∧
    (lock.copy.replace data own).map (fun a => a [.field other,.backing]) = some (some here) ∧
    (own.replace data lock).map (fun a => a (data ++ [.backing,.item 1])) = some (some here) ∧
    (own.replace data lock).map (fun a => a data) = some none := by decide +kernel

def u8 : Numeric := ⟨bytes.source,⟨false,7⟩⟩
def i8 : Numeric := ⟨.native "i8",⟨true,7⟩⟩
def ok (t : Numeric) (n : Int) := (convert (.expect t) nativeInt n).isSome

theorem boundaries :
    ok u8 255 ∧ ¬ok u8 256 ∧ ¬ok u8 (-1) ∧ ok u8 0 ∧
    ok i8 (-128) ∧ ¬ok i8 (-129) ∧ ok i8 127 ∧ ¬ok i8 128 ∧
    ¬ok nativeInt (2^64 + 1) ∧ ¬ok nativeInt (-(2^64) - 1) := by decide +kernel

theorem contexts :
    ¬Operand.admits (.type bytes.source) .asValue ∧
    ¬Operand.admits (.constant (.integer 0)) .destination ∧
    Operand.admits (.constant (.integer 0)) .asValue := by
  simp [Operand.admits]

end Production.Standard.General.TermCases
