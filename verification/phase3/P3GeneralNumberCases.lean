import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 250000000

def nf_big : Files := [("main.thor",include_str "fixtures/numtext-fmtbig/main.thor")]
def nf_round : Files := [("main.thor",include_str "fixtures/numtext-fmtround/main.thor")]
def nf_power : Files := [("main.thor",include_str "fixtures/numtext-fmtpower/main.thor")]
def nf_verb : Files := [("main.thor",include_str "fixtures/numtext-fmtverb/main.thor")]
def nf_unit : Files := [("main.thor",include_str "fixtures/numtext-fmtunit/main.thor")]
def nf_flags : Files := [("main.thor",include_str "fixtures/numtext-fmtflags/main.thor")]
def nf_width : Files := [("main.thor",include_str "fixtures/numtext-fmtwidth/main.thor")]
def nf_copy : Files := [("main.thor",include_str "fixtures/numtext-fmtcopy/main.thor")]
def nf_word : Files := [("main.thor",include_str "fixtures/numtext-fmtword/main.thor")]
def nf_wide : Files := [("main.thor",include_str "fixtures/numtext-fmtwide/main.thor")]
def nf_mixed : Files := [("main.thor",include_str "fixtures/numtext-fmtmixed/main.thor")]
def nf_scale : Files := [("main.thor",include_str "fixtures/numtext-fmtscale/main.thor")]

theorem bigFields :
    Obligations nf_big (printed ["123456789012345678901234567890 | 123,456,789,012,345,678,901,234,567,890 | 0x18EE90FF6C373E0EE4E3F0AD2",
      "Integer Integer(123456789012345678901234567890) 123456789012345678901234567890 1.2345678901234567890123456789E+29"]) ∧
    Obligations nf_verb (printed ["0xff 0xFF 0b11111111 0o377 0z193 +0000255",
      "+000000255  0,000,255 0x0000FF -0x000ff",
      "|     255| Integer|Integer(255)|     255|"]) ∧
    Obligations nf_unit (printed ["1b 1023B 1.00 KiB -1.5kib",
      "1.00YiB 1,024.00 YiB"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem decimalFields :
    Obligations nf_round (printed ["0.12 0.38 -0.12 -0.38 12.5%",
      "1/8 1/8 Rational(1, 8) Rational +00001/8"]) ∧
    Obligations nf_power (printed ["1e+04 1.000E+04 9999.95 10,000.0",
      "0.0001 1e-05 0.000000e+00"]) ∧
    Obligations nf_flags (printed ["[2] [2] [2e+00] [    2/1] [+002/1]",
      "-0.0 0 0"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem nativeFields :
    Obligations nf_word (printed ["1.00 KiB 1024.00 +1.0e+03 1.02e+03 102400%",
      "1E+06 0 7e+04"]) ∧
    Obligations nf_wide (printed ["u128 340,282,366,920,938,463,463,374,607,431,768,211,455 0xffffffffffffffffffffffffffffffff 3.403e+38",
      "i8 -13 -000013 -0xd"]) ∧
    Obligations nf_mixed (printed ["9|    +9|+009| u32|009",
      "12|   +12|+012| int|012"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem effectFields :
    Obligations nf_width (printed ["8",
      "7",
      "9",
      "7",
      "0000008|      9"]) ∧
    Obligations nf_copy (printed ["3.14286 (22/7)"]) ∧
    Obligations nf_scale (printed ["1023.00B 1024kib -1 b",
      "1e+06 0.3333  5.00  "]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
