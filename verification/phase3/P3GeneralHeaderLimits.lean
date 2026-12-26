import P3GeneralHeaderCases
import P3GeneralReplayChecks
import P3GeneralEmbeddedLimits

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 95000
set_option maxHeartbeats 220000000

-- Lack of a reading is not a diagnostic. The CLI checks these edits
-- independently, including the types in unselected and blank positions.
theorem headerTypeLimits :
    [fieldChange mh_header "s=\"π!\"" "s=7",
     fieldChange mh_single "a=\"different\"" "a=false",
     fieldChange mh_branch "\"eight\"" "9",
     fieldChange mh_branch "8,\"eight\"" "8",
     fieldChange mh_branch "unreachable()" "panic()",
     fieldChange mh_branch "a,b:=" "a,a:=",
     fieldChange mh_immutable "fmt.println(s)" "s=\"new\"\n    fmt.println(s)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem blankTypeLimits :
    [fieldChange mh_blank "f\"bye {3}\"" "false",
     fieldChange mh_blank "f\"bye {3}\"" "missing",
     fieldChange mh_blank "2,f\"bye {3}\"" "2",
     fieldChange mh_blank "1,f\"hello {2}\"" "1,f\"hello {2}\",3",
     fieldChange mh_blankstore "set[int]{1,2}" "missing",
     fieldChange mh_set "1,1,2,3,3" "1,1,\"bad\"",
     fieldChange mh_set "3 in s" "false in s"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem setTypeLimits :
    [fieldChange mh_setkeep "f\"no {2}\"" "false",
     fieldChange mh_select "flag:=false" "flag:=0",
     fieldChange mh_call "1,\"one\"" "true,\"one\"",
     fieldChange mh_call "n,s:=pair()" "n,s,t:=pair()",
     fieldChange mh_switchcounter "case:break" "case:missing,\"abc\"",
     fieldChange mh_switchcounter "s:=\"old\"" "s:> \"old\"",
     fieldChange mh_live "b:=s" "s:=s"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

-- Require a real violation and a precise final source span. These
-- variants only run in the flow model. Cleanup at a scope boundary
-- points to the binding, and a defer points to the deferred operation.
theorem headerStale :
    FailsAt (fieldChange mh_alias "delete(b)" "delete(b)\n    delete(b)")
      ("/p/main.thor",129,138) ∧
    FailsAt (fieldChange mh_live "fmt.println(s)" "fmt.println(b)")
      ("/p/main.thor",128,142) ∧
    FailsAt (fieldChange mh_defswap "delete(old)" "delete(s)")
      ("/p/main.thor",77,86) ∧
    FailsAt (fieldChange mh_aliasset "delete(a)" "delete(a)\n    fmt.println(1 in b)")
      ("/p/main.thor",150,152) ∧
    FailsAt (fieldChange mh_aliasset "delete(a)" "delete(a)\n    delete(b)")
      ("/p/main.thor",136,145) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

theorem headerCleanupLimits :
    FailsAt (fieldChange mh_rescope "fmt.println(s)" "fmt.println(s)\n    delete(s)")
      ("/p/main.thor",53,54) ∧
    FailsAt (fieldChange mh_duo "delete(b)" "delete(a)")
      ("/p/main.thor",132,141) ∧
    FailsAt (fieldChange mh_reshuffle "fmt.println(s,t)" "fmt.println(s,t)\n    delete(t)")
      ("/p/main.thor",115,124) ∧
    FailsAt (fieldChange mh_keyscope "fmt.println(len(s),1 in s)" "delete(s)")
      ("/p/main.thor",53,54) ∧
    FailsAt (fieldChange mh_single "fmt.println(a,b)" "delete(b)")
      ("/p/main.thor",91,100) := by
  refine ⟨atSource ?_,atSource ?_,atSource ?_,atSource ?_,atSource ?_⟩ <;> decide +kernel

-- A second evaluation, the wrong binding after a write or an early
-- cleanup cannot pass just because execution stopped returning data.
theorem headerWrongOutcomes :
    [(mh_duo,["b 2 b 2"]), (mh_skiptext,["3 after"]),
     (mh_defswap,["one 1 two 2"]), (mh_deferred,["pong","ping"]),
     (mh_twice,["1 4"]), (mh_switchcounter,["id 3 4"]),
     (mh_switchcounter,["id 4 5"]), (mh_set,["5 true true"]),
     (mh_order,["2 1 true true"]), (mh_live,["later","later"])].all
      (fun (fs,wrong) => (confirm api requested host (input fs .build) 4000).any
        fun answer => decide (answer ≠ printed wrong)) := by decide +kernel

-- Both readers must agree on the entire final state for temporary
-- results, even when there is no subsequent observation of the bytes.
def discardLine (part : String) := withBody ("_=" ++ part ++ "; fmt.println(7)")

theorem discardOverlap :
    (mh_blankalone :: ["f\"a {3}\"", "set[int]{3,2}", "(set[int]{3,2})", "set[int]{}", "(\"hello\")", "set[int]{3}", "(f\"a {3}\")"].map discardLine).all
      (fun fs => decide (Compare.priorReplay fs = some (printed ["7"])) &&
                 decide (Compare.fresh fs = some (printed ["7"]))) := by
  decide +kernel

-- A manual string and owned comprehensions receive no implicit
-- release from a blank. Each reader may choose its own object ID,
-- but it must retain the actual storage and its outstanding owner.
def outstandingOne (answer : Option Flow.Answer) : Bool := answer.any fun v =>
  decide (v.output = (printed ["7"]).output) && decide (v.result = .returned []) &&
  match v.shared.owners, v.shared.objects with
  | [(owner,_)],[(key,data)] => decide (owner = key) && !data.bits.isEmpty
  | _,_ => false

theorem discardOwner :
    ["f!\"test {8}\"", "set[int]{i for i in 1..<3}", "[i for i in 0..<3]"].all
      (fun part => outstandingOne (Compare.priorReplay (discardLine part)) &&
                   outstandingOne (Compare.fresh (discardLine part))) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
