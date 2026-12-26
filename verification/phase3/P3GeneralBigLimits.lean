import P3GeneralBigCases
import P3GeneralFieldCases
import P3GeneralIntersections

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 130000000

-- A runtime resource cannot be substituted for an ordinary project
-- package, including a collection rebound under a standard spelling.
def runtimeContext := Packages.context host (input big_runtime .build)

theorem runtimeIdentity :
    Packages.fromRuntime runtimeContext "/p" "thor:big" ∧
    Packages.fromRuntime runtimeContext "/p" "thor:parallel/native" ∧
    ¬Packages.fromRuntime runtimeContext "/p" "thor:unavailable" ∧
    ¬Packages.fromRuntime {runtimeContext with roots := [("thor","/other")]} "/p" "thor:big" ∧
    ¬Opened.authorized {runtimeContext with roots := [("thor","/other")]} "thor:big" ∧
    ¬Opened.authorized runtimeContext "thor:unavailable" ∧
    Compare.prior big_runtime = some .pending ∧ Compare.prior big_operators = some .pending := by
  decide +kernel

-- A failed reading is not a diagnostic. Independently require the
-- original-site diagnostic for the first ten edits in the CLI tests.
theorem numericLimits :
    [fieldChange bn_wide "Integer(high)" "high + Integer(1)",
     fieldChange bn_wide "340282366920938463463374607431768211455" "340282366920938463463374607431768211456",
     fieldChange bn_generic "twice(Integer(7))" "Integer(7) + Rational(5,6)",
     fieldChange bn_frac "n := q.numerator" "q.numerator = 4\n    n := q.numerator",
     fieldChange bn_generic "Rational(5, 6)" "Rational(5, 0)",
     fieldChange bn_generic "Rational(5, 6)" "Rational(5, 2-2)",
     fieldChange bn_literal "Integer(3.0)" "Integer(1.25)",
     fieldChange bn_literal "Integer(3.0)" "Integer(3)/0",
     fieldChange bn_literal "Integer(3.0)" "Integer(3)**-1",
     fieldChange bn_literal "Integer(3.0)" "Integer(3)<<-1",
     fieldChange bn_replace "denominator=-6" "numerator=-6",
     fieldChange bn_replace "import \"thor:big\"" "import * \"thor:big\"",
     fieldChange bn_replace "    q :=" "    big := 7\n    q :=",
     fieldChange bn_replace "big.clone(q)" "big.clone(true)",
     fieldChange bn_replace "big.set_fraction(&q" "big.set_fraction(q",
     fieldChange bn_zeros "n.Rational" "x.Rational",
     fieldChange bn_generic "v + v" "v + Rational(3, 4)"].all
        (fun fs => (openMain fs).isNone) := by
  decide +kernel

-- A conclusion on an absent execution does not count as a control.
theorem numericMutations :
    execution bn_effects = some (printed ["-8","6","5","-3/4 -3/5 true"]) ∧
    execution bn_effects ≠ some (printed ["6","-8","5","-3/4 -3/5 true"]) ∧
    execution bn_effects ≠ some (printed ["-8","6","5","-3/5 -3/5 true"]) ∧
    execution bn_frac = some (printed ["7/12 true true"]) ∧
    execution bn_frac ≠ some (printed ["1/4 false false"]) ∧
    execution bn_wide = some (printed ["340282366920938463454151235394913435647"]) ∧
    execution bn_wide ≠ some (printed ["-9223372036854775809"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
