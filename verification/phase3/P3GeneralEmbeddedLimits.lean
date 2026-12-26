import P3GeneralEmbeddedCases
import P3GeneralFieldCases
import P3GeneralIntersections

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 75000
set_option maxHeartbeats 120000000

-- Lack of a complete tree must never be used as evidence of a
-- diagnostic. The CLI tests check all nine edits at the original sites.
theorem embeddedLimits :
    [fieldChange ag_local "p.x = p.y + 2" "q.x = 7",
     fieldChange ag_local "p.x = p.y + 2" "p.bad = 6",
     fieldChange ag_owned "b := Box{x}" "b := Box{n=x, n=x}",
     fieldChange ag_owned "b := Box{x}" "b := Box{true}",
     fieldChange ag_nested "part := row.money.ratio.numerator" "row.money.ratio.numerator = Integer(1)\n    part := Integer(9)",
     fieldChange ag_view "e.view[0] = 11" "frozen.view[0] = 11",
     fieldChange ag_zeros "tag: bool" "tag: int, tag: bool",
     fieldChange ag_site "fmt.println(y)" "fmt.println(y)\n    fmt.println(x)",
     fieldChange ag_owned "x := Integer(8)" "x := Integer(8)\n    d :> Box{x}\n    d.n = Integer(3)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- This test asks for an actual invalid access at a source site and a
-- reachable trace. Running out of work cannot prove it.
def failureSite (fs : Files) : Option Site := do
  let m ← openMain fs
  let trace ← Flow.violation 900 (start m) []
  trace.getLast?

def FailsAt (fs : Files) (site : Site) :=
  ∃ m : Main, openMain fs = some m ∧
    ∃ trace, trace.getLast? = some site ∧ Vetting.Failure (Flow.memory m.project.machine) trace ∧
      ¬ Vetting.Safe (Flow.memory m.project.machine)

theorem atSource {fs site} (hit : failureSite fs = some site) : FailsAt fs site := by
  obtain ⟨m,built,found⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨trace,path,last⟩ := Option.bind_eq_some_iff.mp found
  have entered : Vetting.Reach (Flow.memory m.project.machine) (start m) [] :=
    .start ⟨[],[],Flow.emptyInput,inputs m [] []⟩
  have failAt := Flow.failed entered path
  exact ⟨m,built,trace,last,failAt,fun ok => Vetting.incompatible ok failAt⟩

-- A direct read before the release already produced an independent
-- number. A read through an older whole-record copy must fail here.
theorem embeddedLifetime :
    FailsAt (fieldChange ag_owned "_ = header" "fmt.println(header.n == 8)")
      ("/p/main.thor",204,212) ∧
    FailsAt (fieldChange ag_owned "_ = header" "delete(header.n)")
      ("/p/main.thor",192,208) ∧
    FailsAt (fieldChange ag_owned "delete(b.n)" "b.n = Integer(4); fmt.println(header.n == 8)")
      ("/p/main.thor",206,214) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

theorem embeddedOrder :
    Compare.fresh ag_order = some (printed ["30","12","true true"]) ∧
    Compare.fresh ag_order ≠ some (printed ["12","30","true true"]) ∧
    Compare.fresh ag_order ≠ some (printed ["30","30","12","true true"]) ∧
    Compare.fresh ag_swap ≠ some (printed ["true false"]) ∧
    Compare.fresh ag_zeros ≠ some (printed ["true false true","true true"]) := by
  decide +kernel
end Production.Standard.General.Reference.Surface.Tests
