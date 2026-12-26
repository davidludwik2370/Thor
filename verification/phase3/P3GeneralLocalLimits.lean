import P3GeneralLocalCases
import P3GeneralFieldCases
import P3GeneralIntersections

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 130000000

-- A host request cannot read a runtime binder, authorize an
-- unselected call with effects, recurse through itself, or recover
-- from an unsupported expression by evaluating it on the target.
theorem closedLimits :
    [fieldChange hr_branches "x := #run choose(3)" "input := 3\n    x := #run choose(input)",
     fieldChange hr_defer "inc(4)" "missing(4)",
     fieldChange hr_defer "inc(4)" "inc(#runtime inc(3))",
     fieldChange hr_inner "a := #run inc(1)" "a := #run inc(n)",
     fieldChange hr_two "n += 1" "n += _",
     fieldChange hr_defer "return x+1" "fmt.println(x); return x+1",
     fieldChange hr_defer "inc(4)" "inc(4, 5)",
     fieldChange hr_inner "#run inc(1)" "#run combine(1)",
     fieldChange hr_defer "return x+1" "if x < 0 { fmt.println(1) }; return x+1",
     fieldChange hr_defer "inc(4)" "inc(#run missing(2))",
     fieldChange hr_skip "for _, i" "for i, i",
     fieldChange hr_callback "#run pick(twice, 21)" "#run pick(unknown, 21)"].all
      (fun fs => (openMain fs).isNone) := by
  decide +kernel

-- A missing answer on either side cannot count as agreement.
theorem hostChanges :
    Compare.matchesBoth hr_inner ∧ Compare.matchesBoth hr_callback ∧
    Compare.fresh hr_local = some (printed ["13/9"]) ∧
    Compare.fresh hr_local ≠ some (printed ["2/3"]) ∧
    Compare.fresh hr_skip = some (printed ["15"]) ∧
    Compare.fresh hr_skip ≠ some (printed ["9"]) ∧
    Compare.fresh hr_inner = some (printed ["5"]) ∧
    Compare.fresh hr_inner ≠ some (printed ["3"]) := by
  decide +kernel

-- The source can have a value without deciding the corresponding
-- production obligation. In particular a native safety checker
-- can still decline to establish cleanup at a repeated conversion.
def loopFn : Files := fieldChange hr_loop "product :: proc" "product :: fn"

theorem repeatedConversion :
    Compare.fresh loopFn = some (printed ["true 15511210043330985984000000"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
