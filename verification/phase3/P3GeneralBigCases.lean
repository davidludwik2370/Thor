import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 145000000

def bn_digits : Files := [("main.thor",include_str "fixtures/bignum-bndigits/main.thor")]
def bn_replace : Files := [("main.thor",include_str "fixtures/bignum-bnreplace/main.thor")]
def bn_generic : Files := [("main.thor",include_str "fixtures/bignum-bngeneric/main.thor")]
def bn_swap : Files := [("main.thor",include_str "fixtures/bignum-bnswap/main.thor")]
def bn_frac : Files := [("main.thor",include_str "fixtures/bignum-bnfrac/main.thor")]
def bn_owned : Files := [("main.thor",include_str "fixtures/bignum-bnowned/main.thor")]
def bn_ops : Files := [("main.thor",include_str "fixtures/bignum-bnops/main.thor")]
def bn_effects : Files := [("main.thor",include_str "fixtures/bignum-bneffects/main.thor")]
def bn_zeros : Files := [("main.thor",include_str "fixtures/bignum-bnzeros/main.thor")]
def bn_text : Files := [("main.thor",include_str "fixtures/bignum-bntext/main.thor")]
def bn_power : Files := [("main.thor",include_str "fixtures/bignum-bnpower/main.thor")]
def bn_wide : Files := [("main.thor",include_str "fixtures/bignum-bnwide/main.thor")]
def bn_source : Files := [("main.thor",include_str "fixtures/bignum-bnsource/main.thor")]
def bn_compound : Files := [("main.thor",include_str "fixtures/bignum-bncompound/main.thor")]
def bn_invalid : Files := [("main.thor",include_str "fixtures/bignum-bninvalid/main.thor")]
def big_runtime : Files := [("demo.thor",include_str "big_runtime.thor")]
def big_operators : Files := [("demo.thor",include_str "big_operators.thor")]
def bn_pair : Files := [("main.thor",include_str "fixtures/bignum-bnpair/main.thor")]
def bn_literal : Files := [("main.thor",include_str "fixtures/bignum-bnliteral/main.thor")]

theorem numericText :
    Obligations bn_digits (printed ["true 1234567890123456789012345678901234567890",
      "false true"]) ∧
    Obligations bn_invalid (printed ["false true false true"]) ∧
    Obligations bn_text (printed ["true true 5/3 true"]) ∧
    Obligations bn_pair (printed ["-7/2 true false true"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem numericSlots :
    Obligations bn_replace (printed ["true true",
      "-2/3 1/3"]) ∧
    Obligations bn_source (printed ["true true"]) ∧
    Obligations bn_owned (printed ["21"]) ∧
    Obligations bn_zeros (printed ["true",
      "false",
      "true"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem numericTypes :
    Obligations bn_generic (printed ["12 14 5/3"]) ∧
    Obligations bn_wide (printed ["340282366920938463454151235394913435647"]) ∧
    Obligations bn_literal (printed ["true"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem numericOps :
    Obligations bn_ops (printed ["true true true true",
      "true true true"]) ∧
    Obligations bn_frac (printed ["7/12 true true"]) ∧
    Obligations bn_power (printed ["9999999999999999800000000000000001 true"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem numericWrites :
    Obligations bn_effects (printed ["-8",
      "6",
      "5",
      "-3/4 -3/5 true"]) ∧
    Obligations bn_swap (printed ["true true"]) ∧
    Obligations bn_compound (printed ["true"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem numericRuntime :
    Obligations big_runtime (printed ["Integer: 123456789012345678901234567890123456789012345678901234567890",
      "Zero: 0/1",
      "Finite: 1/10",
      "Repeating: 1/6",
      "Normalized: -3/4",
      "Updated: 22/13",
      "Independent copy: -3/4",
      "Numerator: 22",
      "Denominator: 13",
      "All big-number runtime examples passed."]) := by
  -- Each show call now also creates, reads and retires a local string slot.
  refine fromFiles (n := 1400) ?_ ?_ ?_ <;> decide +kernel

theorem numericOperators :
    Obligations big_operators (printed ["Exact product: 15241578753238836750495351562536198787501905199875019052100",
      "Updated a: 50",
      "Independent b: 11",
      "-7 / 3: -2",
      "-7 % 3: -1",
      "-7 %% 3: 2",
      "7 %% -3: -2",
      "Complement: -6",
      "Arithmetic shift: -4",
      "Xor: 6",
      "Power: 1606938044258990275541962092341162602522202993782792835301376",
      "1/3 + 1/4: 7/12",
      "Exact remainder: 1/3",
      "Negative power: 27/8",
      "Generic Integer: 5",
      "Explicit conversion: 5",
      "All big-number runtime operator examples passed."]) := by
  refine fromFiles (n := 1800) ?_ ?_ ?_ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
