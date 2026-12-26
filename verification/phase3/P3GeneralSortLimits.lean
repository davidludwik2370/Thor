import P3GeneralSortCases
import P3GeneralFieldCases
import P3GeneralSortProofs

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


-- Addressable locations, named ports, and result cardinality are checked
-- before a service can contribute any observation.
theorem badNumericArgs :
    [fieldChange ord_named "s=\"b0\"" "base=2",
     fieldChange ord_named "s=\"b0\"" "raw=\"b0\"",
     fieldChange ord_named "s=\"b0\"" "s=12",
     fieldChange ord_named "base=12" "base=\"12\"",
     fieldChange ord_named "base=12,s=\"b0\"" "base=12",
     fieldChange ord_base "x,ok" "x,ok,t"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem badServiceArgs :
    [fieldChange ord_sliced "fmt.println(a,x)" "x[0] = 0; fmt.println(a,x)",
     fieldChange ord_data "data=a" "source=a",
     fieldChange ord_normal "basic.sorted(a)" "basic.sorted(3)",
     fieldChange ord_alias "b.sorted" "basic.sorted",
     fieldChange ord_namedelse "or_else 97" "or_else true",
     fieldChange ord_normal "defer delete(x)" "defer delete(xx)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- Imports are local to a file. Only change the second file.
def selectedChange (before after : String) : Files :=
  sorted_example.map fun (name,src) =>
    (name, if name == "selected.thor" then Packages.Tests.substitute src before after else src)

theorem siblingIsolation :
    [selectedChange "sorted([]int" "basic.sorted([]int",
     selectedChange "print(\"selected:\", result)" "print(sum(result))",
     selectedChange "/ sorted, print" "/ print"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

def orderedObservation (fs : Files) := confirm api requested host (input fs .build) 4800

-- Disallow in-place sorting, duplicate removal, substituted failure
-- values, wrapping, reversed side effects and eager status projection.
theorem serviceControls :
    orderedObservation ord_normal ≠ some (printed ["[2, -1, 0, 4] [2, -1, 0, 4]"]) ∧
    orderedObservation ord_locked ≠ some (printed ["[-4, 3, 5]"]) ∧
    orderedObservation ord_opt ≠ some (printed ["0 99"]) ∧
    orderedObservation ord_overflow ≠ some (printed ["-9223372036854775808 true -9223372036854775808 true"]) ∧
    orderedObservation ord_callorder ≠ some (printed ["str","rad","11 true"]) ∧
    orderedObservation ord_namedelse ≠ some (printed ["97 71"]) := by decide +kernel

end Production.Standard.General.Reference.Surface.Tests
