import P3GeneralFieldCases
import P3GeneralAllocationCases
import P3GeneralAllocationProofs

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


def policyDecision (fs : Files) := policyGate host (input fs .build)

-- A stopped check also entails a path and failure of the positive
-- source reader for every interface, by Surface.denied.
def policyStops (fs : Files) := policyDecision fs == some false

theorem noProject {fs : Files} (stopped : policyStops fs) : openMain fs = none :=
  (denied (eq_of_beq stopped)).1 api requested

theorem stopDirect :
    [fieldChange charge_module "return n+1" "tmp ~:= make([]int, 2); _ = tmp; return n+1",
     fieldChange charge_unused "x := [1,2]" "x ~:= make([]int,2)",
     fieldChange charge_called "return n+1" "tmp ~:= make([]int, 2); _ = tmp; return n+1",
     fieldChange charge_cycle "return a(n-1)" "tmp ~:= make([]int, 2); _ = tmp; return a(n-1)",
     fieldChange charge_deferred "p^ += 1" "tmp ~:= make([]int, 2); _ = tmp; p^ += 1",
     fieldChange charge_rec "return 0" "tmp ~:= make([]int, 2); _ = tmp; return 0",
     fieldChange charge_reporting "panic(\"zero\")" "tmp ~:= make([]int, 2); _ = tmp; panic(\"zero\")"].all policyStops = true := by
  decide +kernel

theorem stopStaged :
    [fieldChange charge_retained "return use(3)" "return use(6)",
     fieldChange charge_runtime "\nrun ::" "\n@(no_alloc) run ::",
     fieldChange charge_generic "return n+n" "tmp ~:= make([]int, 2); _ = tmp; return n+n",
     fieldChange charge_runtime "run :: proc() -> int { x ~:= #run g(2); return len(x) }" "@(no_alloc) run :: proc() -> int { x := #run g(2); return len(x) }"].all policyStops = true := by
  decide +kernel

theorem stopCallbacks :
    [fieldChange charge_indirect "return x+1" "tmp ~:= make([]int, 2); _ = tmp; return x+1",
     fieldChange charge_alias "return x+1" "tmp ~:= make([]int, 2); _ = tmp; return x+1",
     fieldChange charge_worker "return x+1" "tmp ~:= make([]int, 2); _ = tmp; return x+1",
     fieldChange charge_swap "return x+1" "tmp ~:= make([]int, 2); _ = tmp; return x+1",
     fieldChange charge_stable "return x+1" "tmp ~:= make([]int, 2); _ = tmp; return x+1",
     fieldChange charge_swap "k = inc" "if x>0 { k = inc }"].all policyStops = true := by
  decide +kernel

theorem stopBodies :
    [fieldChange charge_main "x := [1,2,3]" "x ~:= make([]int,3)",
     fieldChange charge_defaulted "return n+1" "tmp ~:= make([]int, 2); _ = tmp; return n+1",
     fieldChange charge_textlit "\"abc\"" "f\"value {1}\"",
     fieldChange charge_block "continue" "tmp ~:= make([]int, 2); _ = tmp; continue",
     fieldChange charge_short "return !b || b" "return !b || len(make([]int,3))>0"].all policyStops = true := by
  decide +kernel

theorem stopCleanup :
    [fieldChange charge_release "drain ::" "@(no_alloc) drain ::",
     fieldChange charge_dispose "drain ::" "@(no_alloc) drain ::",
     fieldChange charge_printarg "fmt.println(n+1)" "fmt.println(make([]int,n))"].all policyStops = true := by
  decide +kernel

theorem stopSiblings :
    [fieldChange charge_cross "return n + 2" "tmp ~:= make([]int, 2); _ = tmp; return n + 2",
     fieldChange charge_scoped "return n+2" "tmp ~:= make([]int, 2); _ = tmp; return n+2",
     fieldChange charge_omit "return 8" "tmp ~:= make([]int, 2); _ = tmp; return 8"].all policyStops = true := by
  decide +kernel

theorem stopMalformed :
    [fieldChange charge_local "@(no_alloc)" "@(no_alloc, no_alloc)",
     fieldChange charge_local "@(no_alloc)" "@(no_alloc=true)"].all (fun fs =>
       (policyDecision fs).isNone && (openMain fs).isNone) = true := by
  decide +kernel

theorem stopTemporary :
    [fieldChange charge_deferred "defer inc(p); inc(p)" "defer delete(make([]int,3)); inc(p)"].all policyStops = true := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
