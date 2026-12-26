import P3GeneralFileRules
import P3GeneralOverlapCases

namespace Production.Standard.General.Source.FileRules.Tests
open PartC Control.Cases Source.Cases
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

-- The header is already tokenized. Keep its real byte offsets.
def page (u : Frontend.Unit) (file suffix : String) : Frontend.Unit :=
  {u with file := ⟨"lib",file,ThorInput.word ("package main" ++ suffix ++ "\n")⟩
          pieces := [⟨ThorInput.word "package",0⟩,⟨ThorInput.word "main",8⟩,⟨[59],12⟩]}

theorem sources (u : Frontend.Unit) :
    let original := page u "body.thor" ""
    let moved := page u "other.thor" " /*odin-bounds*/"
    let active := [original,moved,page u "body.odin" ""]
    atSite active ("lib/body.thor",8,12) = some .thor ∧
    atSite active ("lib/other.thor",8,12) = some .migrated ∧
    mode (page u "body.thor" "\n/*odin-bounds*/") = some .thor ∧
    atSite active ("lib/body.odin",8,12) = some .odin ∧
    atSite active ("lib/body.thor",12,48) = none ∧
    atSite (original :: active) ("lib/body.thor",8,12) = none := by
  dsimp only
  repeat' apply And.intro
  all_goals cbv

theorem changed {pages : List Frontend.Unit} {s : Rules W} {f : Wiring.Form}
    (wrong : atSite pages (literal 5).atSource = some .odin) :
    ¬Wiring.Connects (restrict pages s) f body := by
  intro link
  have marked := anchored link cold
  rw [wrong] at marked
  contradiction

theorem absent (s : Rules W) (f : Wiring.Form) : ¬Wiring.Connects (restrict [] s) f body := by
  intro link
  have fromFile := anchored link cold
  cases fromFile

end Production.Standard.General.Source.FileRules.Tests
