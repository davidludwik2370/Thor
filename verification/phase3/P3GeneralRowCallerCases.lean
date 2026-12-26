import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

def dr_plain : Files := [("main.thor",include_str "fixtures/row-caller-plain/main.thor")]
def dr_one : Files := [("main.thor",include_str "fixtures/row-caller-one/main.thor")]
def dr_wide : Files := [("main.thor",include_str "fixtures/row-caller-wide/main.thor")]
def dr_defer : Files := [("main.thor",include_str "fixtures/row-caller-defer/main.thor")]
def dr_outer : Files := [("main.thor",include_str "fixtures/row-caller-outer/main.thor")]
def dr_early : Files := [("main.thor",include_str "fixtures/row-caller-early/main.thor")]
def dr_late : Files := [("main.thor",include_str "fixtures/row-caller-late/main.thor")]
def dr_consume : Files := [("main.thor",include_str "fixtures/row-caller-consume/main.thor")]
def dr_consume_later : Files := [("main.thor",include_str "fixtures/row-caller-consume_later/main.thor")]
def dr_pair : Files := [("main.thor",include_str "fixtures/row-caller-pair/main.thor")]
def dr_twofiles : Files := [("main.thor",include_str "fixtures/row-caller-twofiles/main.thor"),
  ("proc.thor",include_str "fixtures/row-caller-twofiles/proc.thor")]
def dr_twice : Files := [("main.thor",include_str "fixtures/row-caller-twice/main.thor")]
def dr_branch : Files := [("main.thor",include_str "fixtures/row-caller-branch/main.thor")]
def dr_noprint : Files := [("main.thor",include_str "fixtures/row-caller-noprint/main.thor")]
def dr_back : Files := [("main.thor",include_str "fixtures/row-caller-back/main.thor")]
def dr_combo : Files := [("main.thor",include_str "fixtures/row-caller-combo/main.thor")]
def dr_retry : Files := [("main.thor",include_str "fixtures/row-caller-retry/main.thor")]
def dr_guarded : Files := [("main.thor",include_str "fixtures/row-caller-guarded/main.thor")]

theorem drainTables :
    Obligations dr_plain (printed ["2"]) ∧
    Obligations dr_one (printed ["1"]) ∧
    Obligations dr_wide (printed ["5"]) := by
  refine ⟨fromFiles (n := 1800) ?_ ?_ ?_,fromFiles (n := 1800) ?_ ?_ ?_,
    fromFiles (n := 1800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem drainScheduling :
    Obligations dr_outer (printed ["2"]) ∧
    Obligations dr_defer (printed ["2"]) ∧
    Obligations dr_noprint (printed []) := by
  refine ⟨fromFiles (n := 1800) ?_ ?_ ?_,fromFiles (n := 1800) ?_ ?_ ?_,
    fromFiles (n := 1800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem drainExits :
    Obligations dr_early (printed ["2"]) ∧
    Obligations dr_late (printed ["2"]) ∧
    Obligations dr_guarded (printed ["2"]) := by
  refine ⟨fromFiles (n := 1800) ?_ ?_ ?_,fromFiles (n := 1800) ?_ ?_ ?_,
    fromFiles (n := 1800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem drainCombines :
    Obligations dr_consume (printed ["2"]) ∧
    Obligations dr_consume_later (printed ["2"]) ∧
    Obligations dr_combo (printed ["2"]) := by
  refine ⟨fromFiles (n := 1800) ?_ ?_ ?_,fromFiles (n := 1800) ?_ ?_ ?_,
    fromFiles (n := 1800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem drainShared :
    Obligations dr_pair (printed ["3"]) ∧
    Obligations dr_back (printed ["3"]) ∧
    Obligations dr_twice (printed ["3","2"]) := by
  refine ⟨fromFiles (n := 1800) ?_ ?_ ?_,fromFiles (n := 1800) ?_ ?_ ?_,
    fromFiles (n := 1800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem drainBranches :
    Obligations dr_branch (printed ["2"]) ∧
    Obligations dr_retry (printed ["2"]) ∧
    Obligations dr_twofiles (printed ["2"]) := by
  refine ⟨fromFiles (n := 1800) ?_ ?_ ?_,fromFiles (n := 1800) ?_ ?_ ?_,
    fromFiles (n := 1800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
