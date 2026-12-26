import P3GeneralReplayChecks
import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000


def ct_read : Files := [("main.thor",include_str "fixtures/contract-surface-read/main.thor")]
def ct_write : Files := [("main.thor",include_str "fixtures/contract-surface-write/main.thor")]
def ct_both : Files := [("main.thor",include_str "fixtures/contract-surface-both/main.thor")]
def ct_view : Files := [("main.thor",include_str "fixtures/contract-surface-view/main.thor")]
def ct_alias : Files := [("main.thor",include_str "fixtures/contract-surface-alias/main.thor")]
def ct_protect : Files := [("main.thor",include_str "fixtures/contract-surface-protect/main.thor")]
def ct_moved : Files := [("main.thor",include_str "fixtures/contract-surface-moved/main.thor")]
def ct_owned : Files := [("main.thor",include_str "fixtures/contract-surface-owned/main.thor")]
def ct_direct : Files := [("main.thor",include_str "fixtures/contract-surface-direct/main.thor")]
def ct_ret : Files := [("main.thor",include_str "fixtures/contract-surface-ret/main.thor")]
def ct_deferred : Files := [("main.thor",include_str "fixtures/contract-surface-deferred/main.thor")]
def ct_inner : Files := [("main.thor",include_str "fixtures/contract-surface-inner/main.thor")]
def ct_conditional : Files := [("main.thor",include_str "fixtures/contract-surface-conditional/main.thor")]
def ct_negative : Files := [("main.thor",include_str "fixtures/contract-surface-negative/main.thor")]
def ct_two : Files := [("main.thor",include_str "fixtures/contract-surface-two/main.thor")]
def ct_unused : Files := [("main.thor",include_str "fixtures/contract-surface-unused/main.thor")]
def ct_noalloc : Files := [("main.thor",include_str "fixtures/contract-surface-noalloc/main.thor")]
def ct_cross : Files := [("helpers.thor",include_str "fixtures/contract-surface-cross/helpers.thor"),
  ("main.thor",include_str "fixtures/contract-surface-cross/main.thor")]
def ct_nested : Files := [("main.thor",include_str "fixtures/contract-surface-nested/main.thor")]
def ct_relay : Files := [("main.thor",include_str "fixtures/contract-surface-relay/main.thor")]
def ct_discard : Files := [("main.thor",include_str "fixtures/contract-surface-discard/main.thor")]
def ct_exclusive : Files := [("main.thor",include_str "fixtures/contract-surface-exclusive/main.thor")]

theorem contractPermissions :
    Obligations ct_read (printed ["17"]) ∧
    Obligations ct_write (printed ["6"]) ∧
    Obligations ct_both (printed ["45"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

theorem contractViews :
    Obligations ct_view (printed ["13"]) ∧
    Obligations ct_alias (printed ["32"]) ∧
    Obligations ct_protect (printed ["0"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

theorem contractOwners :
    Obligations ct_moved (printed ["3"]) ∧
    Obligations ct_owned (printed ["4"]) ∧
    Obligations ct_direct (printed []) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

theorem contractLifetimes :
    Obligations ct_ret (printed ["4"]) ∧
    Obligations ct_deferred (printed ["2"]) ∧
    Obligations ct_inner (printed ["3","1"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

theorem contractFlags :
    Obligations ct_conditional (printed ["true"]) ∧
    Obligations ct_negative (printed ["true"]) ∧
    Obligations ct_two (printed ["false true"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

theorem contractCoverage :
    Obligations ct_unused (printed ["9"]) ∧
    Obligations ct_noalloc (printed ["0"]) ∧
    Obligations ct_cross (printed ["10"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

theorem contractForwarding :
    Obligations ct_nested (printed ["17"]) ∧
    Obligations ct_relay (printed ["3"]) ∧
    Obligations ct_discard (printed ["2"]) ∧
    Obligations ct_exclusive (printed ["5","5"]) := by
  refine ⟨fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_,
    fromFiles (n := 1600) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
