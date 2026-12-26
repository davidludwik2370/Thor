import P3GeneralNumberCases
import P3GeneralFieldCases
import P3GeneralIntersections

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 75000
set_option maxHeartbeats 120000000

theorem numberLimits :
    [fieldChange nf_round "{a:.2f}" "{a:g}",
     fieldChange nf_round "{a:.2f}" "{a:X}",
     fieldChange nf_round "{a:.2f}" "{a:,}",
     fieldChange nf_big "{x:,}" "{x:,s}",
     fieldChange nf_big "{x}" "{x:h}",
     fieldChange nf_verb "{a:#x}" "{a:,x}",
     fieldChange nf_width "0{width()}d" "0{true}d",
     fieldChange nf_width "0{width()}d" "0{item(3)}d",
     fieldChange nf_mixed "{x:04T}" "{x:^04T}"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- A value moved after its own width, a duplicated call, truncation,
-- premature unit promotion and rounding half away all change the result.
theorem wrongConversion :
    Compare.fresh nf_width = some (printed ["8","7","9","7","0000008|      9"]) ∧
    Compare.fresh nf_width ≠ some (printed ["7","8","7","9","0000008|      9"]) ∧
    Compare.fresh nf_width ≠ some (printed ["8","7","9","0000008|      9"]) ∧
    Compare.fresh nf_width ≠ some (printed ["8","7","9","9","7","0000008|      9"]) ∧
    Compare.fresh nf_wide ≠ some (printed ["u128 18,446,744,073,709,551,615 0xffffffffffffffff 1.845e+19",
      "i8 -13 -000013 -0xd"]) ∧
    Compare.fresh nf_scale ≠ some (printed ["1023.00B 1mib -1 b","1e+06 0.3333  5.00  "]) ∧
    Compare.fresh nf_round ≠ some (printed ["0.13 0.38 -0.13 -0.38 12.5%",
      "1/8 1/8 Rational(1, 8) Rational +00001/8"]) := by
  decide +kernel

-- The call has consumed the first fresh identity. A stored int is
-- still present when execution traps, before normal frame cleanup.
def widthFrame : Shared :=
  (claim (Authority.enter Literal.initial []) 1 0 (Pilot.encode (BitVec.ofInt 64 (-1)))).2.shared

-- The u128 declaration also owns a local slot. Spell the 2^64 byte
-- pattern here rather than deriving it from the encoder under test.
def wideFrame : Shared :=
  (claim (Authority.enter Literal.initial []) 1 0
    ⟨"u128",[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[]⟩).2.shared

-- Trap at the nested width, before rendering. Truncation of the
-- second operand to 64 bits would turn it into a successful zero.
theorem numberWidthSites :
    Obligations (withBody "w := -1; fmt.println(f\"{Integer(42):{w}d}\")")
      ⟨[],.trapped ("/p/main.thor",89,90) "width",widthFrame⟩ ∧
    Obligations (withBody "w := u128(18446744073709551616); fmt.println(f\"{Integer(42):{w}d}\")")
      ⟨[],.trapped ("/p/main.thor",113,114) "width",wideFrame⟩ := by
  refine ⟨fromFiles (n := 800) ?_ ?_ ?_,fromFiles (n := 800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
