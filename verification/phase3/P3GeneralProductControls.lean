import P3GeneralProductCases
namespace Production.Standard.General.History.SourcePlace.Calls.Products.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open General.Reference.ClosedTests (api requested)

set_option synthInstance.maxSize 512

def mismatched : List Files := [
  fieldChange inRecord "result.inner.data" "result.inner.marker",
  fieldChange inRecord "result.part" "result.inner.data",
  fieldChange fromRecord ".read(p.a.data)" ".read(p.b.data)",
  fieldChange splitPack ".return_owned(saved)" ".return_owned(sav)",
  fieldChange splitPack ".return_owned(saved)" ".return_owned(saved), .return_owned(saved)",
  fieldChange inRecord "marker=7" "inner=Inner{data=make([]int, 2)}",
  fieldChange splitPack "xs[1:], make([]int, 2)" "xs[1:]",
  fieldChange splitPack "xs[1:], make([]int, 2)" "xs[1:], make([]int, 2), 0"]

def changed : List Files := [
  fieldChange fromRecord "p.a.data[1:]" "p.b.data[1:]",
  fieldChange fromRecord "rest.data, p.a.data" "rest.data, p.b.data",
  fieldChange splitPack "xs[1:], make([]int, 2)" "make([]int, 2), xs[1:]",
  fieldChange splitPack "make([]int, 2)" "xs[:]",
  fieldChange inRecord "delete(c.inner.data)" "",
  fieldChange inRecord "delete(c.inner.data)" "delete(c.inner.data)\n    delete(b.inner.data)",
  fieldChange inRecord "fmt.println(b.inner.data[1])" "fmt.println(c.part[0])",
  fieldChange repeated "delete(t)" "",
  fieldChange repeated "delete(t)" "delete(s)",
  fieldChange handoff "fmt.println(s[1])" "fmt.println(b[1])",
  fieldChange handoff "delete(s)" "delete(b)",
  fieldChange throughMove "delete(t)" "delete(s)"]


-- Do not count a missing parse as a test of the ownership rules.
-- Distinguish a bad promise, failed history and an unpaid normal exit.
def diagnosis (fs : Files) : Option String := do
  let p ← program host (input fs .build)
  let some (zs,a) := Replay.walk (project p) 250 (beginAt p) | return "history stopped"
  match a.result with
  | .failed why => return why
  | .returned [] =>
    let ds ← Replay.ledger (beginAt p).1 [] (zs.map (Replay.event (project p)))
    return if ds.isEmpty then "empty" else "outstanding"
  | _ => none

theorem formation : mismatched.all (fun fs => (program host (input fs .build)).isNone) := by
  decide +kernel

theorem phaseOfFailure :
    changed.mapM diagnosis = some [
      "wrong result parent","wrong result parent","wrong result parent","missing return authority",
      "outstanding","history stopped","history stopped","outstanding",
      "history stopped","history stopped","history stopped","history stopped"] := by
  decide +kernel

theorem noCertificate : changed.all (fun fs => (inspectSource host (input fs .build) 250).isNone) := by
  decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Products.Tests
