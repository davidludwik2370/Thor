import P3GeneralReplayChecks
import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000



def sp_flat : Files := [("main.thor",include_str "fixtures/spread-visit-flat/main.thor")]
def sp_unique : Files := [("main.thor",include_str "fixtures/spread-visit-unique/main.thor")]
def sp_locked : Files := [("main.thor",include_str "fixtures/spread-visit-locked/main.thor")]
def sp_dynamic : Files := [("main.thor",include_str "fixtures/spread-visit-dynamic/main.thor")]
def sp_empty : Files := [("main.thor",include_str "fixtures/spread-visit-empty/main.thor")]
def sp_once : Files := [("main.thor",include_str "fixtures/spread-visit-once/main.thor")]
def sp_snapshot : Files := [("main.thor",include_str "fixtures/spread-visit-snapshot/main.thor")]
def sp_filtered : Files := [("main.thor",include_str "fixtures/spread-visit-filtered/main.thor")]
def sp_set : Files := [("main.thor",include_str "fixtures/spread-visit-set/main.thor")]
def sp_map : Files := [("main.thor",include_str "fixtures/spread-visit-map/main.thor")]
def sp_merge : Files := [("main.thor",include_str "fixtures/spread-visit-merge/main.thor")]
def sp_growing : Files := [("main.thor",include_str "fixtures/spread-visit-growing/main.thor")]
def sp_reserve : Files := [("main.thor",include_str "fixtures/spread-visit-reserve/main.thor")]
def sp_fixed : Files := [("main.thor",include_str "fixtures/spread-visit-fixed/main.thor")]
def sp_index : Files := [("main.thor",include_str "fixtures/spread-visit-index/main.thor")]
def sp_base : Files := [("main.thor",include_str "fixtures/spread-visit-base/main.thor")]
def sp_local : Files := [("main.thor",include_str "fixtures/spread-visit-local/main.thor")]
def sp_host : Files := [("main.thor",include_str "fixtures/spread-visit-host/main.thor")]
def sp_alias : Files := [("main.thor",include_str "fixtures/spread-visit-alias/main.thor")]
def sp_mutate : Files := [("main.thor",include_str "fixtures/spread-visit-mutate/main.thor")]
def sp_guard : Files := [("main.thor",include_str "fixtures/spread-visit-guard/main.thor")]
def sp_repeat : Files := [("main.thor",include_str "fixtures/spread-visit-repeat/main.thor")]
def sp_chain : Files := [("main.thor",include_str "fixtures/spread-visit-chain/main.thor")]

theorem spreadHeaders :
    Obligations sp_flat (printed ["[1, 2, 2, 3]"]) ∧
    Obligations sp_unique (printed ["3"]) ∧
    Obligations sp_locked (printed ["[1, 2, 2, 3]"]) ∧
    Obligations sp_dynamic (printed ["4","2"]) ∧
    Obligations sp_empty (printed ["0"]) := by
  refine ⟨fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_⟩ <;> decide +kernel

theorem spreadControl :
    Obligations sp_once (printed ["0","10","1","2","12","[1, 2, 2, 3]"]) ∧
    Obligations sp_snapshot (printed ["[1, 3, 2, 3, 3, 3]","3"]) ∧
    Obligations sp_filtered (printed ["[2, 3, 1, 2]"]) ∧
    Obligations sp_guard (printed ["0"]) ∧
    Obligations sp_mutate (printed ["[1, 3, 2, 3]"]) := by
  refine ⟨fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_⟩ <;> decide +kernel

theorem spreadKeys :
    Obligations sp_set (printed ["2","true"]) ∧
    Obligations sp_map (printed ["20","2"]) ∧
    Obligations sp_merge (printed ["10","3"]) ∧
    Obligations sp_growing (printed ["[3, 4, 3, 4]"]) ∧
    Obligations sp_reserve (printed ["[0, 5, 0, 5]"]) := by
  refine ⟨fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_⟩ <;> decide +kernel

theorem spreadSlices :
    Obligations sp_fixed (printed ["[2, 5, 2, 5]"]) ∧
    Obligations sp_index (printed ["[2, 3]"]) ∧
    Obligations sp_base (printed ["[2, 3]"]) ∧
    Obligations sp_local (printed ["[3, 3]"]) := by
  refine ⟨fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_⟩ <;> decide +kernel

theorem spreadCopies :
    Obligations sp_alias (printed ["[2, 3, 2, 3]"]) ∧
    Obligations sp_repeat (printed ["0","2","4"]) ∧
    Obligations sp_chain (printed ["2"]) ∧
    Obligations sp_host (printed ["1","6"]) := by
  refine ⟨fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_⟩ <;> decide +kernel

def sp_global : Files := [("main.thor",include_str "fixtures/spread-visit-global/main.thor")]
def sp_filterhost : Files := [("main.thor",include_str "fixtures/spread-visit-filterhost/main.thor")]
def sp_inner : Files := [("main.thor",include_str "fixtures/spread-visit-inner/main.thor")]
def sp_ignored : Files := [("main.thor",include_str "fixtures/spread-visit-ignored/main.thor")]
def sp_simple : Files := [("main.thor",include_str "fixtures/spread-visit-simple/main.thor")]
def sp_bycall : Files := [("main.thor",include_str "fixtures/spread-visit-bycall/main.thor")]
def sp_chainhost : Files := [("main.thor",include_str "fixtures/spread-visit-chainhost/main.thor")]
def sp_late : Files := [("main.thor",include_str "fixtures/spread-visit-late/main.thor")]
def sp_before : Files := [("main.thor",include_str "fixtures/spread-visit-before/main.thor")]
def sp_shadow : Files := [("main.thor",include_str "fixtures/spread-visit-shadow/main.thor")]
def sp_callforward : Files := [("main.thor",include_str "fixtures/spread-visit-callforward/main.thor")]
def sp_ordinary : Files := [("main.thor",include_str "fixtures/spread-visit-ordinary/main.thor")]

theorem spreadConstants :
    Obligations sp_global (printed ["1","6"]) ∧
    Obligations sp_filterhost (printed ["2","4"]) ∧
    Obligations sp_inner (printed ["3","6"]) ∧
    Obligations sp_ignored (printed ["0"]) ∧
    Obligations sp_simple (printed ["3"]) ∧
    Obligations sp_bycall (printed ["4 9"]) ∧
    Obligations sp_chainhost (printed ["3"]) := by
  refine ⟨fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_⟩ <;> decide +kernel

theorem spreadForwards :
    Obligations sp_late (printed ["6"]) ∧
    Obligations sp_before (printed ["3"]) ∧
    Obligations sp_shadow (printed ["3"]) ∧
    Obligations sp_callforward (printed ["1"]) ∧
    Obligations sp_ordinary (printed ["7"]) := by
  refine ⟨fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests

