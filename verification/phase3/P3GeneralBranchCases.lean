import P3GeneralCycleCases

namespace Production.Standard.General.Reference.Surface
open PartC
open Resolved.Core (Expr)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000

-- Every predicate in a keyed switch uses this binding. Inspection
-- of the default and probing later alternatives cannot duplicate init.
theorem captureSubject (p : Site) (init body : Expr) (rows) (exhaustive : Bool) :
    Decision.close ⟨p,some init,rows,exhaustive⟩ body = .local [(p,[])] init body := rfl

theorem firstHit (x y : Expr) (rest : List Expr) {e : Expr}
    (h : joined (y :: rest) = some e) :
    joined (x :: y :: rest) = some (.conditional x (.literal (.data (.flag true))) e) := by
  rw [joined,h]
  · rfl
  · simp

namespace Tests
open Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)

def orderProgram : Files := [("main.thor",include_str "fixtures/switch-order/main.thor")]
def orderOutput := printed ["1","2","200","3","2","3","200","5","2","3","4","100","10","50","51","52","6","7","12"]

def packsProgram : Files := [("main.thor",include_str "fixtures/switch-packs/main.thor")]
def packsOutput := printed ["1","2","3","7","seven","2","two","3.5"]

def storesProgram : Files := [("main.thor",include_str "fixtures/switch-stores/main.thor")]
def storesOutput := printed ["0","1","3","[10, 20]","0","1","4","20","10","[20, 10]","1","31","3"]

def rangesProgram : Files := [("main.thor",include_str "fixtures/switch-ranges/main.thor")]
def rangesOutput := printed ["3","4","6","2","3","20","2","99","99"]

theorem choiceCommands :
    Obligations switchFiles (printed ["5"]) ∧
    Obligations orderProgram orderOutput ∧ Obligations packsProgram packsOutput := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

def overlapProgram : Files := [("main.thor",include_str "fixtures/switch-overlap/main.thor")]

theorem storesAndLabels :
    Obligations overlapProgram (printed ["11","11","11","44","55","3"]) ∧
    Obligations storesProgram storesOutput ∧ Obligations rangesProgram rangesOutput := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

-- No run of a selected arm can justify an ill-formed nonselected arm.
theorem wrongDecisions :
    ["v := switch 1 { case 1: 7 }; fmt.println(v)",
     "v := switch 1 { case 1: 7; case: false }; fmt.println(v)",
     "v := switch 1 { case 1: 7; case: break }; fmt.println(v)",
     "v := switch 1 { case 1: 7; case: fallthrough }; fmt.println(v)",
     "switch 2 { case 2: fmt.println(1); case 2: fmt.println(2) }",
     "switch 2 { case: fmt.println(1); case: fmt.println(2) }",
     "switch 2 { case 1..=4: fmt.println(1); case 4: fmt.println(2) }",
     "switch { case < 3: fmt.println(1) }",
     "switch 2 { case 2: continue }",
     "switch 2 { case 2: fallthrough; fmt.println(3) }",
     "x, y := 4, 9; x, y = switch 1 { case 1: break; case: 7 }",
     "x := 5; x = switch 1 { case 1: break }",
     "x := 5; x += switch 1 { case 1: break; case: 1 }",
     "fallthrough"].all
      (fun src => (openMain (withBody src)).isNone) = true := by
  decide +kernel

-- Contrast a store skipped after both addresses with exiting the loop.
-- An unselected result containing a call need not execute.
theorem armShape :
    execution (withBody
      "v := 3; v = (switch v { case 3: break; case: 9 }); fmt.println(v)") =
      some (printed ["3"]) ∧
    execution (withBody
      "n := 1; switch n { case: fmt.println(5); fallthrough; case 2: fmt.println(7) }") =
      some (printed ["5","7"]) ∧
    execution (withBody
      "n := 2; switch n { case: fmt.println(5); fallthrough; case 2: fmt.println(7) }") =
      some (printed ["7"]) ∧
    execution (withBody
      "k :: 1; n := 3; fmt.println(switch n { case < k: 7; case: 5 })") =
      some (printed ["5"]) := by
  decide +kernel

end Tests
end Production.Standard.General.Reference.Surface
