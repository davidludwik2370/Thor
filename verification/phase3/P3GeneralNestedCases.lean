import P3GeneralReplayChecks
import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000


def nk_literal : Files := [("main.thor",include_str "fixtures/nested-slice-literal/main.thor")]
def nk_negative : Files := [("main.thor",include_str "fixtures/nested-slice-negative/main.thor")]
def nk_alias : Files := [("main.thor",include_str "fixtures/nested-slice-alias/main.thor")]
def nk_replace : Files := [("main.thor",include_str "fixtures/nested-slice-replace/main.thor")]
def nk_cut : Files := [("main.thor",include_str "fixtures/nested-slice-cut/main.thor")]
def nk_locked : Files := [("main.thor",include_str "fixtures/nested-slice-locked/main.thor")]
def nk_triple : Files := [("main.thor",include_str "fixtures/nested-slice-triple/main.thor")]
def nk_empty : Files := [("main.thor",include_str "fixtures/nested-slice-empty/main.thor")]
def nk_annotated : Files := [("main.thor",include_str "fixtures/nested-slice-annotated/main.thor")]
def nk_capture : Files := [("main.thor",include_str "fixtures/nested-slice-capture/main.thor")]
def nk_place : Files := [("main.thor",include_str "fixtures/nested-slice-place/main.thor")]
def nk_loop : Files := [("main.thor",include_str "fixtures/nested-slice-loop/main.thor")]
def nk_mutate : Files := [("main.thor",include_str "fixtures/nested-slice-mutate/main.thor")]
def nk_nested : Files := [("main.thor",include_str "fixtures/nested-slice-nested/main.thor")]
def nk_read : Files := [("main.thor",include_str "fixtures/nested-slice-read/main.thor")]
def nk_write : Files := [("main.thor",include_str "fixtures/nested-slice-write/main.thor")]
def nk_alloc : Files := [("main.thor",include_str "fixtures/nested-slice-alloc/main.thor")]
def nk_scoped : Files := [("main.thor",include_str "fixtures/nested-slice-scoped/main.thor")]
def nk_drain : Files := [("main.thor",include_str "fixtures/nested-slice-drain/main.thor")]
def nk_detached : Files := [("main.thor",include_str "fixtures/nested-slice-detached/main.thor")]
def nk_moved : Files := [("main.thor",include_str "fixtures/nested-slice-moved/main.thor")]
def nk_defer : Files := [("main.thor",include_str "fixtures/nested-slice-defer/main.thor")]
def nk_byref : Files := [("main.thor",include_str "fixtures/nested-slice-byref/main.thor")]
def nk_views : Files := [("main.thor",include_str "fixtures/nested-slice-views/main.thor")]
def nk_collect : Files := [("main.thor",include_str "fixtures/nested-slice-collect/main.thor")]
def nk_runname : Files := [("main.thor",include_str "fixtures/nested-slice-runname/main.thor")]

theorem nestedHeaders :
    Obligations nk_literal (printed ["3","2","0"]) ∧
    Obligations nk_empty (printed ["0"]) ∧
    Obligations nk_annotated (printed ["9"]) ∧
    Obligations nk_locked (printed ["3"]) ∧
    Obligations nk_runname (printed ["17"]) := by
  refine ⟨fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem nestedAliases :
    Obligations nk_negative (printed ["2","1"]) ∧
    Obligations nk_alias (printed ["9"]) ∧
    Obligations nk_replace (printed ["9","3"]) ∧
    Obligations nk_cut (printed ["6"]) ∧
    Obligations nk_triple (printed ["2","9"]) ∧
    Obligations nk_views (printed ["5"]) := by
  refine ⟨fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem nestedOrder :
    Obligations nk_capture (printed ["4","3","2","1","0","3"]) ∧
    Obligations nk_place (printed ["0","1","3"]) ∧
    Obligations nk_loop (printed ["0 2","1 0","2 2"]) ∧
    Obligations nk_mutate (printed ["1","1"]) ∧
    Obligations nk_nested (printed ["1","2","2","3"]) ∧
    Obligations nk_collect (printed ["[2, 0, 2]"]) := by
  refine ⟨fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem nestedCalls :
    Obligations nk_read (printed ["2"]) ∧
    Obligations nk_write (printed ["4"]) ∧
    Obligations nk_byref (printed ["1","1"]) := by
  refine ⟨fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem nestedCleanup :
    Obligations nk_alloc (printed ["0","5"]) ∧
    Obligations nk_scoped (printed ["2","0"]) ∧
    Obligations nk_drain (printed ["1","2"]) ∧
    Obligations nk_detached (printed ["9"]) ∧
    Obligations nk_moved (printed ["2"]) ∧
    Obligations nk_defer (printed ["4"]) := by
  refine ⟨fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_,
    fromFiles (n := 2000) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
