import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 90000000

def member_gather : Files := [("main.thor",include_str "fixtures/member-gather/main.thor")]
def gather_order : Files := [("main.thor",include_str "fixtures/gather-order/main.thor")]
def gather_change : Files := [("main.thor",include_str "fixtures/gather-change/main.thor")]
def gather_empty : Files := [("main.thor",include_str "fixtures/gather-empty/main.thor")]
def gather_shadow : Files := [("main.thor",include_str "fixtures/gather-shadow/main.thor")]
def gather_range : Files := [("main.thor",include_str "fixtures/gather-range/main.thor")]
def gather_endpoints : Files := [("main.thor",include_str "fixtures/gather-endpoints/main.thor")]
def gather_last : Files := [("main.thor",include_str "fixtures/gather-last/main.thor")]
def gather_inner : Files := [("main.thor",include_str "fixtures/gather-inner/main.thor")]

theorem gatherVisits :
    Obligations member_gather (printed ["true"]) ∧
    Obligations gather_order (printed ["8","1","6","2","3","10","2 6 10"]) ∧
    Obligations gather_change (printed ["1 5 7 2"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

theorem gatherEmpty :
    Obligations gather_empty (printed ["0 0 false"]) ∧
    Obligations gather_shadow (printed ["5 8 7"]) ∧
    Obligations gather_range (printed ["3 4"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

theorem gatherBounds :
    Obligations gather_endpoints (printed ["-2","1","4","3","-2 1 0"]) ∧
    Obligations gather_last (printed ["1 9223372036854775807"]) ∧
    Obligations gather_inner (printed ["1","2","3","1","1","2","3","4","2"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

-- Both sides still have to type check when the source is empty.
theorem gatherKinds :
    (openMain (withBody "xs ~:= [true for i in 0..<0]; fmt.println(len(xs))")).isSome = false ∧
    (openMain (withBody "xs ~:= [i for i in 0..<0 if i]; fmt.println(len(xs))")).isSome = false ∧
    (openMain (withBody "xs ~:= [i for i,i in [1,2]]; fmt.println(len(xs))")).isSome = false ∧
    (openMain (withBody "xs ~:= [x for x in x]; fmt.println(len(xs))")).isSome = false ∧
    (openMain (withBody "xs ~:= [i for i in 0..<2]; fmt.println(i)")).isSome = false ∧
    (openMain (withBody "xs ~:> [i for i in 0..<2]; xs[0] = 7")).isSome = false ∧
    (openMain (withBody "xs ~:= [i for i in 0..<2]; xs[0] = 7")).isSome = true := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
