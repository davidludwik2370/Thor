import P3GeneralContractCases
import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000


-- A malformed summary must stop during linkage. A failed effect
-- judgment must have a specific cause, not merely an unknown case.
def contractIssue (fs : Files) : Option String := do
  let hs ← table host (input fs .build)
  let top ← callingConvention host.host hs
  guard (Ownership.required top)
  let ds ← files top
  let some env := Ownership.link top ds | return "link"
  for (_,spec) in env do
    match Contracts.verify env spec with
    | .error (some cause) => return cause.rule
    | .error none => return "unknown"
    | .ok _ => continue
  none

def contractStops (fs : Files) (before after cause : String) : Bool :=
  let changed := fieldChange fs before after
  changed != fs && contractIssue changed == some cause && (openMain changed).isNone

theorem contractReadLimits :
    contractStops ct_write ".write(xs)" ".read(xs)" "contract-read" ∧
    contractStops ct_unused "return xs[0]" "xs[0] = 2; return xs[0]" "contract-read" ∧
    contractStops ct_noalloc "return xs[0]" "delete(xs); return 0" "contract-read" ∧
    contractStops ct_write ".write(xs)" ".write(other)" "link" ∧
    contractStops ct_write ".read(xs)" ".read(xs), .consume(xs)" "link" ∧
    contractStops ct_write ".read(xs)" ".read(xs), .read(xs)" "link" := by
  decide +kernel

theorem contractCallLimits :
    contractStops ct_moved "fmt.println(b[0])" "fmt.println(a[0])" "contract-check" ∧
    contractStops ct_moved "move(a)" "move(a[:])" "contract-check" ∧
    contractStops ct_moved "dispose(b)" "dispose(b); dispose(b)" "contract-check" ∧
    contractStops ct_moved "a := make" "a ~:= make" "contract-check" ∧
    contractStops ct_view "fmt.println(b[1])" "delete(a); fmt.println(b[1])" "contract-check" ∧
    contractStops ct_alias "put(c, 32)" "delete(a); put(c, 32)" "contract-check" ∧
    contractStops ct_exclusive "fmt.println(at(b))" "fmt.println(a[0]); fmt.println(at(b))" "contract-exclusive" ∧
    contractStops ct_both ".read(xs)" ".exclusive(xs)" "contract-check" := by
  decide +kernel

theorem contractReturnLimits :
    contractStops ct_view ".return_view(xs)" ".return_owned" "contract-read" ∧
    contractStops ct_view "return xs[1:]" "return make([]int,1)" "contract-return-view" ∧
    contractStops ct_owned "return xs" "return xs[:]" "contract-take" ∧
    contractStops ct_owned "defer delete(b)" "" "contract-return-owned" ∧
    contractStops ct_moved "return xs" "defer delete(xs); return xs" "contract-return-owned" ∧
    contractStops ct_moved ".take(xs)" ".consume(xs)" "contract-consume" ∧
    contractStops ct_deferred "defer delete(xs)" "" "contract-consume" ∧
    contractStops ct_owned "move(a)" "move(a[1:])" "contract-check" := by
  decide +kernel

theorem contractConditionLimits :
    contractStops ct_conditional "delete(xs); return true" "return true" "contract-guard" ∧
    contractStops ct_conditional "if !ok" "if ok" "contract-check" ∧
    contractStops ct_negative "if !kept" "if kept" "contract-guard" ∧
    contractStops ct_conditional "if ok}" "if seen}" "link" ∧
    contractStops ct_two "if !x" "if !y" "contract-check" ∧
    contractStops ct_two "if !y" "if !x" "contract-check" ∧
    contractStops ct_discard "if ok { return }" "if !ok { return }" "contract-check" ∧
    contractStops ct_conditional "if !ok { delete(a) }" "delete(a)" "contract-check" := by
  decide +kernel

theorem contractTraceLimits :
    Compare.fresh ct_two ≠ some (printed ["true false"]) ∧
    Compare.fresh ct_nested ≠ some (printed ["0"]) ∧
    Compare.fresh ct_inner ≠ some (printed ["1","3"]) ∧
    Compare.fresh ct_cross ≠ some (printed ["0"]) := by
  decide +kernel

-- A size parameter is evaluated at the allocation site. Do not use
-- the compiler's current verification limit to define the semantics.
def ctSized : Files :=
  fieldChange (fieldChange ct_owned "proc() -> []int { return make([]int, 4)"
    "proc(size: int) -> []int { return make([]int, size)") "a := fresh()" "a := fresh(4)"

theorem contractSizedResult : Obligations ctSized (printed ["4"]) := by
  refine fromFiles (n := 1600) ?_ ?_ ?_ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
