import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 145000000

def hr_big : Files := [("main.thor",include_str "fixtures/staging-hostbig/main.thor")]
def hr_ratio : Files := [("main.thor",include_str "fixtures/staging-hostratio/main.thor")]
def hr_loop : Files := [("main.thor",include_str "fixtures/staging-hostloop/main.thor")]
def hr_branches : Files := [("main.thor",include_str "fixtures/staging-hostbranches/main.thor")]
def hr_inner : Files := [("main.thor",include_str "fixtures/staging-hostinner/main.thor")]
def hr_skip : Files := [("main.thor",include_str "fixtures/staging-hostskip/main.thor")]
def hr_two : Files := [("main.thor",include_str "fixtures/staging-hosttwo/main.thor")]
def hr_local : Files := [("main.thor",include_str "fixtures/staging-hostlocal/main.thor")]
def hr_callback : Files := [("main.thor",include_str "fixtures/staging-hostcallback/main.thor")]
def hr_defer : Files := [("main.thor",include_str "fixtures/staging-hostdefer/main.thor")]
def big_comptime : Files := [("demo.thor",include_str "big_comptime.thor")]

theorem closedNumbers :
    Obligations hr_big (printed ["246913578024691357802469135780 true"]) ∧
    Obligations hr_ratio (printed ["23/30"]) ∧
    Obligations hr_loop (printed ["true 15511210043330985984000000"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem closedCalls :
    Obligations hr_branches (printed ["9 5"]) ∧
    Obligations hr_inner (printed ["5"]) ∧
    Obligations hr_callback (printed ["42"]) ∧
    Obligations hr_defer (printed ["6"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem closedVisits :
    Obligations hr_skip (printed ["15"]) ∧
    Obligations hr_two (printed ["3"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem closedFraction :
    Obligations hr_local (printed ["13/9"]) := by
  refine fromFiles (n := 4000) ?_ ?_ ?_ <;> decide +kernel

theorem closedExample :
    Obligations big_comptime (printed ["22 to the twentieth power: 705429498686404044207947776",
      "Compile-time arbitrary-precision checks passed"]) := by
  refine fromFiles (n := 4000) ?_ ?_ ?_ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
