import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 65000000

def member_array : Files := [("main.thor",include_str "fixtures/member-array/main.thor")]
def member_order : Files := [("main.thor",include_str "fixtures/member-order/main.thor")]
def member_slice : Files := [("main.thor",include_str "fixtures/member-slice/main.thor")]
def member_count : Files := [("main.thor",include_str "fixtures/member-count/main.thor")]
def member_text : Files := [("main.thor",include_str "fixtures/member-text/main.thor")]
def member_const : Files := [("main.thor",include_str "fixtures/member-const/main.thor")]
def member_powers : Files := [("main.thor",include_str "fixtures/member-powers/main.thor")]
def member_live : Files := [("main.thor",include_str "fixtures/member-live/main.thor")]

theorem searchValues :
    Obligations member_array (printed ["true"]) ∧
    Obligations member_order (printed ["3","3","7","8","true","9","10","true","false","true"]) ∧
    Obligations member_slice (printed ["false","true","true","true","false","true"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem searchIntervals :
    Obligations member_count (printed ["1","2","3","false","3","2","3","true","true","true","false","false","true","true","true"]) ∧
    Obligations member_text (printed ["true","false","true","true","true"]) ∧
    Obligations member_const (printed ["true","true","true"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem searchPower :
    Obligations member_powers (printed ["2","3","2","512","3","-9","24","true","512","false"]) ∧
    Obligations member_live (printed ["8","true","8"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem searchKinds :
    (openMain (withBody "fmt.println(1 in [true, false])")).isSome = false ∧
    (openMain (withBody "fmt.println(1 in 2)")).isSome = false ∧
    (openMain (withBody "fmt.println(\"a\" in \"ab\")")).isSome = false ∧
    (openMain (withBody "a := 2; fmt.println(a in 1..<true)")).isSome = false ∧
    (openMain (withBody "a := 2; fmt.println(a ** (-1))")).isSome = false ∧
    (openMain (withBody "fmt.println(2 ** (-1))")).isSome = false ∧
    (openMain (withBody "fmt.println(2 ** 3)")).isSome = true := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
