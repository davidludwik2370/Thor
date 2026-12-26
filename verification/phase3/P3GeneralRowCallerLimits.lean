import P3GeneralRowAgreement
import P3GeneralRowCallerCases
import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

-- Distinguish a known disagreement in the helper or caller from a
-- projection that lacks a rule. A malformed input must not reach
-- a successful project through the other checker.
def batchVerdict (fs : Files) : Option String := do
  let hs ← table host (input fs .build)
  let top ← callingConvention host.host hs
  guard (Ownership.required top && Ownership.Batch.selected top)
  let ds ← files top
  let some u := Ownership.Batch.project top ds | return "unlinked"
  match Ownership.Batch.audit u with
  | .error none => return "unresolved"
  | .error (some e) => return e.rule
  | .ok _ => return "accepted"

def batchMutation (files : Files) (before after reason : String) :=
  let changed := fieldChange files before after
  changed != files && batchVerdict changed == some reason && (openMain changed).isNone

theorem drainBodyFailures :
    batchMutation dr_plain "for row in rows { delete(row) }" "" "contract-drain" ∧
    batchMutation dr_plain "delete(row) }" "delete(row) }\n    delete(rows)" "contract-drain" ∧
    batchMutation dr_plain "    for row in rows { delete(row) }" "    for row in rows { delete(row) }\n    for v in rows { delete(v) }" "contract-drain" ∧
    batchMutation dr_guarded "for v in rows { delete(v) }" "" "contract-guard" := by
  decide +kernel

theorem consumeBodyFailures :
    batchMutation dr_plain ".drain(rows)" ".consume(rows)" "contract-consume" ∧
    batchMutation dr_consume "    delete(rows)" "" "contract-consume" ∧
    batchMutation dr_consume "    for row in rows { delete(row) }\n    delete(rows)" "    delete(rows)\n    for row in rows { delete(row) }" "contract-consume" := by
  decide +kernel

theorem drainCallerFailures :
    batchMutation dr_plain "    clear(xs)" "    clear(xs)\n    clear(xs)" "contract-drain" ∧
    batchMutation dr_plain "fmt.println(len(xs))" "for x in xs { delete(x) }" "contract-drain" ∧
    batchMutation dr_plain "fmt.println(len(xs))" "p := xs[0]; fmt.println(p[0])" "contract-drain" := by
  decide +kernel

theorem drainCallerOpen :
    batchMutation dr_plain "clear(xs)" "delete(xs)\n    clear(xs)" "unresolved" ∧
    batchMutation dr_outer "    clear(xs)" "    clear(xs)\n    delete(xs)" "unresolved" ∧
    batchMutation dr_plain "for i in 0..<len(xs) { xs[i] = make([]int, 1) }" "" "unresolved" ∧
    batchMutation dr_plain "int, 2" "int, 0" "unresolved" := by
  decide +kernel

theorem drainSyntaxOpen :
    batchMutation dr_plain ".drain(rows)" ".drain(other)" "unlinked" ∧
    batchMutation dr_plain "for row in rows { delete(row) }" "for row in rows { delete(row); break }" "unlinked" ∧
    batchMutation dr_plain "clear(xs)" "clear(xs[:])" "unresolved" ∧
    batchMutation dr_pair "dispose(xs, ys)" "dispose(xs, xs)" "unresolved" := by
  decide +kernel

-- An uncalled broken helper is still a mandatory obligation.
theorem unusedDrain :
    batchMutation (fieldChange dr_plain "clear(xs)" "for elem in xs { delete(elem) }")
      "for row in rows { delete(row) }" "" "contract-drain" := by
  decide +kernel

def remainingOuterOwners (fs : Files) : Option (List Nat × Nat × Nat) := do
  let hs ← table host (input fs .build)
  let top ← callingConvention host.host hs
  let u ← Ownership.Batch.project top (← files top)
  let frames ← (Ownership.Batch.audit u).toOption
  let actual ← confirm api requested host (input fs .build) 1800
  guard (actual.output == (printed ["2"]).output && actual.result == .returned [])
  return (frames.map (fun s => (Ownership.Batch.outstanding s).length),
    actual.shared.objects.length,actual.shared.owners.length)

-- A live retained outer slice is a leak, not a bad drain or a second
-- release. Check the static report against the final observed storage.
theorem retainedOuter :
    remainingOuterOwners dr_plain = some ([0],0,0) ∧
    remainingOuterOwners (fieldChange dr_plain "    delete(xs)" "") = some ([1],1,1) := by
  decide +kernel

-- Live row aliases and the two outcomes of conditional consumption can
-- be specified even where the current compiler stops its analysis.
def beforeDrain := fieldChange dr_plain "    clear(xs)"
  "    a := xs[0]\n    a[0] = 11\n    fmt.println(a[0])\n    clear(xs)"

theorem aliasStillLive :
    Obligations beforeDrain (printed ["11","2"]) := by
  refine fromFiles (n := 2200) ?_ ?_ ?_ <;> decide +kernel

theorem aliasAfterDrain :
    batchMutation beforeDrain "fmt.println(len(xs))" "fmt.println(a[0])" "contract-drain" ∧
    batchMutation beforeDrain "fmt.println(len(xs))" "a[0] = 12" "contract-drain" := by
  decide +kernel

def guardedConsumption : Files := [("main.thor",
  "package main\nimport \"core:fmt\"\n@(contract={.consume(rows) if ok})\ntake :: proc(rows: [][]int, go: bool) -> (ok: bool) {\n    if !go { return false }\n    for row in rows { delete(row) }\n    delete(rows)\n    return true\n}\nmain :: proc() {\n    xs := make([][]int, 2)\n    for i in 0..<len(xs) { xs[i] = make([]int, 1) }\n    ok := take(xs, false)\n    if !ok {\n        fmt.println(len(xs))\n        for v in xs { delete(v) }\n        delete(xs)\n    }\n}\n")]

def enters := fieldChange guardedConsumption "take(xs, false)" "take(xs, true)"

theorem bothOutcomes :
    Obligations guardedConsumption (printed ["2"]) ∧
    Obligations enters (printed []) := by
  refine ⟨fromFiles (n := 2000) ?_ ?_ ?_,fromFiles (n := 2000) ?_ ?_ ?_⟩ <;>
    decide +kernel

theorem polarity :
    batchMutation guardedConsumption ".consume(rows) if ok" ".consume(rows) if !ok" "contract-guard" ∧
    batchMutation enters "if !ok {" "if ok {" "unresolved" := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
