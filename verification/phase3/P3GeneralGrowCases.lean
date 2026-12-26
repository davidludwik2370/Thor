import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000

def gr_empty : Files := [("main.thor",include_str "fixtures/growing-empty/main.thor")]
def gr_capacity : Files := [("main.thor",include_str "fixtures/growing-capacity/main.thor")]
def gr_batch : Files := [("main.thor",include_str "fixtures/growing-batch/main.thor")]
def gr_snapshot : Files := [("main.thor",include_str "fixtures/growing-snapshot/main.thor")]
def gr_ordered : Files := [("main.thor",include_str "fixtures/growing-ordered/main.thor")]
def gr_grow : Files := [("main.thor",include_str "fixtures/growing-grow/main.thor")]
def gr_within : Files := [("main.thor",include_str "fixtures/growing-within/main.thor")]
def gr_reserve : Files := [("main.thor",include_str "fixtures/growing-reserve/main.thor")]
def gr_clear : Files := [("main.thor",include_str "fixtures/growing-clear/main.thor")]
def gr_late : Files := [("main.thor",include_str "fixtures/growing-late/main.thor")]
def gr_spread : Files := [("main.thor",include_str "fixtures/growing-spread/main.thor")]
def gr_self : Files := [("main.thor",include_str "fixtures/growing-self/main.thor")]
def gr_loop : Files := [("main.thor",include_str "fixtures/growing-loop/main.thor")]
def gr_lock : Files := [("main.thor",include_str "fixtures/growing-lock/main.thor")]
def gr_pop : Files := [("main.thor",include_str "fixtures/growing-pop/main.thor")]
def gr_spread1 : Files := [("main.thor",include_str "fixtures/growing-spread1/main.thor")]
def gr_header : Files := [("main.thor",include_str "fixtures/growing-header/main.thor")]
def gr_copy : Files := [("main.thor",include_str "fixtures/growing-copy/main.thor")]
def gr_resized : Files := [("main.thor",include_str "fixtures/growing-resized/main.thor")]
def gr_generate : Files := [("main.thor",include_str "fixtures/growing-generate/main.thor")]
def gr_input : Files := [("main.thor",include_str "fixtures/growing-input/main.thor")]
def gr_capture : Files := [("main.thor",include_str "fixtures/growing-capture/main.thor")]
def gr_back : Files := [("main.thor",include_str "fixtures/growing-back/main.thor")]
def gr_range : Files := [("main.thor",include_str "fixtures/growing-range/main.thor")]
def gr_reuse : Files := [("main.thor",include_str "fixtures/growing-reuse/main.thor")]
def gr_none : Files := [("main.thor",include_str "fixtures/growing-none/main.thor")]
def gr_lens : Files := [("main.thor",include_str "fixtures/growing-lens/main.thor")]
def gr_shallow : Files := [("main.thor",include_str "fixtures/growing-shallow/main.thor")]
def gr_fixed : Files := [("main.thor",include_str "fixtures/growing-fixed/main.thor")]
def gr_snaps : Files := [("main.thor",include_str "fixtures/growing-snaps/main.thor")]
def gr_sing : Files := [("main.thor",include_str "fixtures/growing-sing/main.thor")]
def gr_emptyCap : Files := [("main.thor",include_str "fixtures/growing-emptyCap/main.thor")]
def gr_move : Files := [("main.thor",include_str "fixtures/growing-move/main.thor")]
def gr_nested : Files := [("main.thor",include_str "fixtures/growing-nested/main.thor")]
def gr_atCell : Files := [("main.thor",include_str "fixtures/growing-atCell/main.thor")]
def gr_location : Files := [("main.thor",include_str "fixtures/growing-location/main.thor")]
def gr_snapshotCall : Files := [("main.thor",include_str "fixtures/growing-snapshotCall/main.thor")]
def gr_resizeHold : Files := [("main.thor",include_str "fixtures/growing-resizeHold/main.thor")]
def gr_named : Files := [("main.thor",include_str "fixtures/growing-named/main.thor")]
def gr_kinds : Files := [("main.thor",include_str "fixtures/growing-kinds/main.thor")]
def gr_views : Files := [("main.thor",include_str "fixtures/growing-views/main.thor")]
def gr_pre : Files := [("main.thor",include_str "fixtures/growing-pre/main.thor")]
def gr_after : Files := [("main.thor",include_str "fixtures/growing-after/main.thor")]
def gr_index : Files := [("main.thor",include_str "fixtures/growing-index/main.thor")]
def gr_bundled : Files := [("main.thor",include_str "scoped_owners.thor")]

theorem growInitial :
    Obligations gr_empty (printed ["[] 0 0","[5] 1 8"]) ∧
    Obligations gr_emptyCap (printed ["0 3","[17] 3"]) ∧
    Obligations gr_capacity (printed ["[7, 4] [7] 2 2","[7, 4, 8] 8"]) ∧
    Obligations gr_batch (printed ["[0, 0, 1, 2, 3] 12"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growEdits :
    Obligations gr_within (printed ["[9, 0, 11] [9]","[9, 0, 0] 3 3"]) ∧
    Obligations gr_reserve (printed ["[0, 11] 5","[0, 11, 0, 0, 0, 0] 6"]) ∧
    Obligations gr_clear (printed ["[5] [5, 0] 5"]) ∧
    Obligations gr_resized (printed ["[0, 0, 0, 0, 0, 0] 6"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growScalars :
    Obligations gr_pop (printed ["11 [2] 2"]) ∧
    Obligations gr_grow (printed ["[0, 1, 2, 3, 4, 5, 6, 7, 8] 16 8 [2, 3]"]) ∧
    Obligations gr_nested (printed ["8 2 4 1 8 2"]) ∧
    Obligations gr_sing (printed ["10"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growSpreads :
    Obligations gr_spread (printed ["[0, 3, 4] 2 10"]) ∧
    Obligations gr_spread1 (printed ["[0, 4] 1 10"]) ∧
    Obligations gr_self (printed ["[3, 7, 3, 7]"]) ∧
    Obligations gr_none (printed ["[] 0 0 0"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growAliases :
    Obligations gr_header (printed ["[14] [14, 8] [14]"]) ∧
    Obligations gr_shallow (printed ["[0, 2] [0] 1 [0, 2] [0]"]) ∧
    Obligations gr_snapshot (printed ["[5] [5, 2] 3"]) ∧
    Obligations gr_resizeHold (printed ["0 1 [9]","[0] [0]"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growCompositions :
    Obligations gr_generate (printed ["[1, 2, 3, 4, 5]","5"]) ∧
    Obligations gr_reuse (printed ["[7, 8, 9]"]) ∧
    Obligations gr_loop (printed ["0 0","1 1","4 2","[1, 2, 5]"]) ∧
    Obligations gr_range (printed ["[0, 10]","[1]","[2]"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growParameters :
    Obligations gr_back (printed ["[2, 7, 3]"]) ∧
    Obligations gr_lock (printed ["3 3 [0, 0, 0]"]) ∧
    Obligations gr_copy (printed ["2 2 [8, 0, 7]"]) ∧
    Obligations gr_input (printed ["[42] 3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growLocations :
    Obligations gr_atCell (printed ["19 3 22 19"]) ∧
    Obligations gr_location (printed ["1","2","2 22 19"]) ∧
    Obligations gr_kinds (printed ["19 19 19 2 22 19"]) ∧
    Obligations gr_views (printed ["19 19 2 19 2 22 19"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growObservations :
    Obligations gr_capture (printed ["[0, 4] 1 [0, 4]","[0] [0, 4]"]) ∧
    Obligations gr_lens (printed ["2 [0] [0, 2] 1 [0, 2] 2"]) ∧
    Obligations gr_named (printed ["[0, 2] 1 [0, 2]"]) ∧
    Obligations gr_fixed (printed ["[33, 2] 33 7 [33, 2]"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growPassing :
    Obligations gr_snaps (printed ["[0, 2] 1 [0, 2]"]) ∧
    Obligations gr_snapshotCall (printed ["112"]) ∧
    Obligations gr_pre (printed ["2 22 19"]) ∧
    Obligations gr_after (printed ["2 22 19"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growEffects :
    Obligations gr_ordered (printed ["1","3","2","3","[0, 2, 3] 2 3"]) ∧
    Obligations gr_index (printed ["9 9 []"]) ∧
    Obligations gr_move (printed ["[4] 1 [4] [4]"]) ∧
    Obligations gr_late (printed ["[0, 1, 2]"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem growBundled :
    Obligations gr_bundled (printed ["[1, 2, 3] [2, 4, 6] [0, 1, 4, 9, 16]"]) := by
  apply fromFiles (n := 4800) <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
