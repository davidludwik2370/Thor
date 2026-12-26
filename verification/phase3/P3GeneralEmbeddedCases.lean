import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 250000000

def ag_local : Files := [("main.thor",include_str "fixtures/embedded-reclocal/main.thor")]
def ag_site : Files := [("main.thor",include_str "fixtures/embedded-recsite/main.thor")]
def ag_owned : Files := [("main.thor",include_str "fixtures/embedded-recowned/main.thor")]
def ag_nested : Files := [("main.thor",include_str "fixtures/embedded-recnested/main.thor")]
def ag_zeros : Files := [("main.thor",include_str "fixtures/embedded-reczeros/main.thor")]
def ag_swap : Files := [("main.thor",include_str "fixtures/embedded-recswap/main.thor")]
def ag_order : Files := [("main.thor",include_str "fixtures/embedded-recorder/main.thor")]
def ag_return : Files := [("main.thor",include_str "fixtures/embedded-recreturn/main.thor")]
def ag_view : Files := [("main.thor",include_str "fixtures/embedded-recview/main.thor")]
def big_numbers : Files := [("demo.thor",include_str "big_numbers.thor")]

theorem localLayouts :
    Obligations ag_local (printed ["6 4 true 17"]) ∧
    Obligations ag_site (printed ["Pair{a = 4, b = 5}",
      "Pair{b = 6, a = 7}"]) ∧
    Obligations ag_view (printed ["11 true"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem embeddedCopies :
    Obligations ag_owned (printed ["true"]) ∧
    Obligations ag_nested (printed ["4 true false true true"]) ∧
    Obligations ag_return (printed ["true"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem embeddedStores :
    Obligations ag_zeros (printed ["true true true",
      "true true"]) ∧
    Obligations ag_swap (printed ["true true"]) ∧
    Obligations ag_order (printed ["30",
      "12",
      "true true"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem numericTour :
    Obligations big_numbers (printed ["Integer: 123456789012345678901234567890123456789012345678901234567890",
      "Exact decimal: 1000000000000000000000000000000000000001/10000000000000000000000000000000000000000",
      "Zero Integer: 0",
      "Zero Rational: 0/1",
      "Fraction: 22/13",
      "Repeating: 1/6",
      "Original numerator: 22",
      "Original denominator: 13",
      "Replaced fraction: 1/2",
      "Anonymous component: 7",
      "Independent copy: 10",
      "Swapped a: 10",
      "Swapped b: 20",
      "Returned copy: 10",
      "Local return: 123",
      "Direct member copy: 42",
      "All Integer/Rational stage-two examples passed."]) := by
  refine fromFiles (n := 4000) ?_ ?_ ?_ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
