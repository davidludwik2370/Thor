import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 75000000

def choiceOrdering : Files := [("main.thor",include_str "fixtures/choice-order/main.thor")]
def returnSnapshot : Files := [("main.thor",include_str "fixtures/return-capture/main.thor")]
def twoFilePanic : Files := [("helper.thor",include_str "fixtures/two files/helper.thor"),("main.thor",include_str "fixtures/two files/main.thor")]
def loopPost : Files := [("main.thor",include_str "fixtures/control-post/main.thor")]
def pairCleanup : Files := [("main.thor",include_str "fixtures/control-update/main.thor")]
def messageArgs : Files := [("main.thor",include_str "fixtures/control-print/main.thor")]

theorem acrossControls :
    Obligations choiceOrdering (printed ["11","22","0","1","2","4","10","0","2","2","4","8","7","7","3 false","3 false"]) ∧
    Obligations returnSnapshot (printed ["20","1","11","3","21","103","3","8","108","8"]) ∧
    Obligations twoFilePanic (printed []) := by
  refine ⟨fromFiles (n := 2400) ?_ ?_ ?_,fromFiles (n := 2400) ?_ ?_ ?_,
    fromFiles (n := 2400) ?_ ?_ ?_⟩ <;> decide +kernel

theorem loopAndCleanup :
    Obligations loopPost (printed ["leave 0","post 0","body 1","leave 1","post 1","leave 2","after 9"]) ∧
    Obligations pairCleanup (printed ["11 22","1 2","13 24","3 4"]) ∧
    Obligations messageArgs (printed ["1","2","3","n=1 2 3 true"]) := by
  refine ⟨fromFiles (n := 2400) ?_ ?_ ?_,fromFiles (n := 2400) ?_ ?_ ?_,
    fromFiles (n := 2400) ?_ ?_ ?_⟩ <;> decide +kernel

theorem controlMiss :
    (openMain (withBody "for i := 0; i < 2; i += 1 { }; fmt.println(i)")).isSome = false ∧
    (openMain (withBody "for i := 0; i; i += 1 { fmt.println(i) }")).isSome = false ∧
    (openMain (withBody "for i := 0; false; i += false { fmt.println(i) }")).isSome = false ∧
    (openMain (outputs "x,y:int" "defer x = 10; return" "a,b := pair()")).isSome = false ∧
    (openMain (outputs "x,y:int" "defer x += 10; return" "a,b := pair()")).isSome = true ∧
    (openMain (withBody "fmt.println(true, nope)")).isSome = false ∧
    (openMain (withBody "fmt.println(true, 3)")).isSome = true := by decide +kernel

end Production.Standard.General.Reference.Surface.Tests
