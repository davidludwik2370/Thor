import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


def fp_pure_calls : Files := [("demo.thor",include_str "pure_calls.thor")]

-- This theorem concerns the source and its ordinary command duties.
-- Checking the emitted Odin independently is a separate open obligation.
theorem pureCallObservation :
    Obligations fp_pure_calls (printed ["Transitive fn/proc calls passed at compile time and runtime."]) := by
  refine fromFiles (n := 4800) ?_ ?_ ?_ <;> decide +kernel

def fp_root : Files := [("main.thor",include_str "fixtures/finite-root/main.thor")]
def fp_typed : Files := [("main.thor",include_str "fixtures/finite-typed/main.thor")]
def fp_directro : Files := [("main.thor",include_str "fixtures/finite-directro/main.thor")]
def fp_small : Files := [("main.thor",include_str "fixtures/finite-small/main.thor")]
def fp_large : Files := [("main.thor",include_str "fixtures/finite-large/main.thor")]
def fp_zero : Files := [("main.thor",include_str "fixtures/finite-zero/main.thor")]
def fp_negative : Files := [("main.thor",include_str "fixtures/finite-negative/main.thor")]
def fp_negzero : Files := [("main.thor",include_str "fixtures/finite-negzero/main.thor")]
def fp_under : Files := [("main.thor",include_str "fixtures/finite-under/main.thor")]
def fp_numeric : Files := [("main.thor",include_str "fixtures/finite-numeric/main.thor")]
def fp_frac : Files := [("main.thor",include_str "fixtures/finite-frac/main.thor")]
def fp_divide : Files := [("main.thor",include_str "fixtures/finite-divide/main.thor")]
def fp_division : Files := [("main.thor",include_str "fixtures/finite-division/main.thor")]
def fp_rounded : Files := [("main.thor",include_str "fixtures/finite-rounded/main.thor")]
def fp_narrow : Files := [("main.thor",include_str "fixtures/finite-narrow/main.thor")]
def fp_mix : Files := [("main.thor",include_str "fixtures/finite-mix/main.thor")]
def fp_ordered : Files := [("main.thor",include_str "fixtures/finite-ordered/main.thor")]
def fp_tag : Files := [("main.thor",include_str "fixtures/finite-tag/main.thor")]
def fp_stagedalias : Files := [("main.thor",include_str "fixtures/finite-stagedalias/main.thor")]
def fp_stagedsel : Files := [("main.thor",include_str "fixtures/finite-stagedsel/main.thor")]
def fp_late : Files := [("main.thor",include_str "fixtures/finite-late/main.thor")]
def fp_local : Files := [("main.thor",include_str "fixtures/finite-local/main.thor")]
def fp_letassert : Files := [("main.thor",include_str "fixtures/finite-letassert/main.thor")]
def fp_compose : Files := [("main.thor",include_str "fixtures/finite-compose/main.thor")]
def fp_inside : Files := [("main.thor",include_str "fixtures/finite-inside/main.thor")]
def fp_argument : Files := [("main.thor",include_str "fixtures/finite-argument/main.thor")]
def fp_rootarg : Files := [("main.thor",include_str "fixtures/finite-rootarg/main.thor")]
def fp_homonym : Files := [("main.thor",include_str "fixtures/finite-homonym/main.thor")]
def fp_single : Files := [("main.thor",include_str "fixtures/finite-single/main.thor")]
def fp_half : Files := [("main.thor",include_str "fixtures/finite-half/main.thor")]
def fp_atcall : Files := [("main.thor",include_str "fixtures/finite-atcall/main.thor")]
def fp_roundtrip : Files := [("main.thor",include_str "fixtures/finite-roundtrip/main.thor")]
def fp_order : Files := [("main.thor",include_str "fixtures/finite-order/main.thor")]
def fp_lazy : Files := [("main.thor",include_str "fixtures/finite-lazy/main.thor")]
def fp_equality : Files := [("main.thor",include_str "fixtures/finite-equality/main.thor")]
def fp_match : Files := [("main.thor",include_str "fixtures/finite-match/main.thor")]
def fp_changed : Files := [("main.thor",include_str "fixtures/finite-changed/main.thor")]
def fp_strings : Files := [("main.thor",include_str "fixtures/finite-strings/main.thor")]
def fp_hostequal : Files := [("main.thor",include_str "fixtures/finite-hostequal/main.thor")]
def fp_moment : Files := [("main.thor",include_str "fixtures/finite-moment/main.thor")]
def fp_diff : Files := [("main.thor",include_str "fixtures/finite-diff/main.thor")]
def fp_shortArray : Files := [("main.thor",include_str "fixtures/finite-shortArray/main.thor")]
def fp_two : Files := [("main.thor",include_str "fixtures/finite-two/main.thor")]
def fp_saved : Files := [("main.thor",include_str "fixtures/finite-saved/main.thor")]
def fp_expr : Files := [("main.thor",include_str "fixtures/finite-expr/main.thor")]
def fp_item : Files := [("main.thor",include_str "fixtures/finite-item/main.thor")]
def fp_direct : Files := [("main.thor",include_str "fixtures/finite-direct/main.thor")]
def fp_indirect : Files := [("main.thor",include_str "fixtures/finite-indirect/main.thor")]
def fp_comparehost : Files := [("main.thor",include_str "fixtures/finite-comparehost/main.thor")]

theorem finiteRoots :
    Obligations fp_root (printed ["3 1.4142135623730951 0.3535533905932738"]) ∧
    Obligations fp_typed (printed ["1.4142135 4 0.5 1.5 17"]) ∧
    Obligations fp_directro (printed ["1.4142135623730951 1.4142135 1.414"]) ∧
    Obligations fp_small (printed ["9.999973e-21 1e-150"]) ∧
    Obligations fp_large (printed ["1e+100 1e-100 1"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem finiteSigns :
    Obligations fp_zero (printed ["0 0 true -0 -0 -0"]) ∧
    Obligations fp_negative (printed ["-0 -0 -0 -0"]) ∧
    Obligations fp_negzero (printed ["-0 -0 0 true 0 -0"]) ∧
    Obligations fp_under (printed ["0 -0 5e-31 -0 -1"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem finiteConstants :
    Obligations fp_numeric (printed ["0.30000000000000004 false 5.551115123125783e-17 true"]) ∧
    Obligations fp_frac (printed ["1 1.5 5 5.5"]) ∧
    Obligations fp_divide (printed ["1 true 1.5 1 0.3333333333333333 0"]) ∧
    Obligations fp_division (printed ["0.33333334 0.3333333333333333 0.3333333333333333 2 -2 -2"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem finiteWidth :
    Obligations fp_rounded (printed ["true 4 5.5924055e+06 true false true"]) ∧
    Obligations fp_narrow (printed ["2.2 2.2 2.200000047683716 42 -1 -1"]) ∧
    Obligations fp_mix (printed ["9 4.5 5 2"]) ∧
    Obligations fp_ordered (printed ["true true true true true true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem finiteGlobal :
    Obligations fp_tag (printed ["3"]) ∧
    Obligations fp_stagedalias (printed ["0.3535533905932738"]) ∧
    Obligations fp_stagedsel (printed ["10"]) ∧
    Obligations fp_late (printed ["4 2"]) ∧
    Obligations fp_local (printed ["1.4142135623730951"]) ∧
    Obligations fp_letassert (printed ["9"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem finiteComposition :
    Obligations fp_compose (printed ["10 5"]) ∧
    Obligations fp_inside (printed ["3"]) ∧
    Obligations fp_argument (printed ["2"]) ∧
    Obligations fp_rootarg (printed ["4"]) ∧
    Obligations fp_homonym (printed ["5"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem finiteHost :
    Obligations fp_single (printed ["1.4142135 1.4142135 true"]) ∧
    Obligations fp_half (printed ["1.414 1.414 true"]) ∧
    Obligations fp_atcall (printed ["6 6"]) ∧
    Obligations fp_roundtrip (printed ["1.6666666 0.6666667 true 2"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem finiteOrder :
    Obligations fp_order (printed ["124 3"]) ∧
    Obligations fp_lazy (printed ["true false"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem arrayStructure :
    Obligations fp_equality (printed ["true true true"]) ∧
    Obligations fp_match (printed ["true true true"]) ∧
    Obligations fp_changed (printed ["false true true true"]) ∧
    Obligations fp_strings (printed ["true true"]) ∧
    Obligations fp_hostequal (printed ["true false"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem comparisonPlaces :
    Obligations fp_moment (printed ["false [4, 8]"]) ∧
    Obligations fp_diff (printed ["true [4, 8]"]) ∧
    Obligations fp_shortArray (printed ["false [8]"]) ∧
    Obligations fp_two (printed ["false [4, 8]"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem comparisonCapture :
    Obligations fp_saved (printed ["true [4, 8] [4, 5]"]) ∧
    Obligations fp_expr (printed ["true [4, 8]"]) ∧
    Obligations fp_item (printed ["true [4, 8]"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem comparisonParameters :
    Obligations fp_direct (printed ["true [4, 8]"]) ∧
    Obligations fp_indirect (printed ["false [4, 8, 6]"]) ∧
    Obligations fp_comparehost (printed ["false false"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
