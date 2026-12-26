import P3GeneralOption
import P3GeneralChoiceCases

namespace Production.Standard.General.Optional.Tests
open PartC Control Control.Cases
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

def boolean : Status W := .boolean (· == 1)
def errorCode : Status W := .error (· == 0)
def produce (status : W) : Code :=
  sequence (emit 1) (values [4,5,6,status])
def fallbacks (s : Status W) (v : W) : Code :=
  fallback s (produce v) 0 [some (mark 2),none,some (mark 3)] (fun _ => emit 8)

theorem discarded :
    matchesMask [1,2,3] [false,true,false] [some 1,none,some 3] ∧
    ¬matchesMask [1,2,3] [false,true,false] [none,some 2,some 3] ∧
    ¬matchesMask [1,2,3] [false,false] [some 1,some 2] ∧
    ¬matchesMask [1,2,3] [false,true,false] [some 1,none,some 2] ∧
    ok (fallbacks boolean 1) [1] (.returned (List.map Pilot.encode [4,5,6])) ∧
    ok (fallbacks boolean 0) [1,8,2,3] (.returned (List.map Pilot.encode [2,0,3])) ∧
    ok (fallbacks errorCode 0) [1] (.returned (List.map Pilot.encode [4,5,6])) ∧
    ok (fallbacks errorCode 5) [1,8,2,3] (.returned (List.map Pilot.encode [2,0,3])) :=
  by decide +kernel

def abrupt (v : W) : Code :=
  .ensure (sequence
    (propagate errorCode (produce v) (site 17) [mark 2,mark 3] (fun _ => emit 9) emit)
    (emit 70)) (fun _ => emit 80)

def force (v : W) : Code :=
  panicOnError errorCode (mark v) (site 42) "f( 4 )" "probe" (fun _ => "lost")

theorem transfer :
    ok (abrupt 0) [1,70,80] ∧
    ok (abrupt 7) [1,9,2,3,7,80] (.returned (List.map Pilot.encode [2,3,7])) ∧
    ¬ok (abrupt 7) [1,9,2,3,7,70,80] ∧
    ok (force 0) [0] ∧
    ok (.ensure (force 7) (fun _ => emit 9)) [7] (.trapped (site 42)
      "unexpected failure\n  expression: f( 4 )\n  procedure: probe\n  error: lost") :=
  by decide +kernel

def nested (go : Bool) : Code :=
  Choice.writeChoice Choice.Tests.signed (site 18) (some (mark 2))
    [([.exactValue 2],if go then .yield [fallbacks boolean 0] else .keep),
     ([],.nonreturning (force 9))] [mark 4,mark 0,mark 5]
    (fun target v => if target == 0 then skip else writePair target v)

theorem composed :
    ok (nested false) [4,0,5,2] ∧
    ok (nested true) [4,0,5,2,1,8,2,3,42,53] ∧
    ¬ok (nested true) [4,0,5,2,1,8,2,42,3,53] := by decide +kernel

end Production.Standard.General.Optional.Tests
