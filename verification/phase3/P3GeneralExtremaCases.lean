import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


def ext_demo : Files := [("demo.thor",include_str "extrema.thor")]

theorem reductionExample :
    Obligations ext_demo (printed ["Spread min/max examples passed."]) := by
  refine fromFiles (n := 4800) ?_ ?_ ?_ <;> decide +kernel

def ext_ordered : Files := [("main.thor",include_str "fixtures/reduce-ordered/main.thor")]
def ext_empty : Files := [("main.thor",include_str "fixtures/reduce-empty/main.thor")]
def ext_many : Files := [("main.thor",include_str "fixtures/reduce-many/main.thor")]
def ext_single : Files := [("main.thor",include_str "fixtures/reduce-single/main.thor")]
def ext_drop : Files := [("main.thor",include_str "fixtures/reduce-drop/main.thor")]
def ext_branch : Files := [("main.thor",include_str "fixtures/reduce-branch/main.thor")]
def ext_exits : Files := [("main.thor",include_str "fixtures/reduce-exits/main.thor")]
def ext_text : Files := [("main.thor",include_str "fixtures/reduce-text/main.thor")]
def ext_notext : Files := [("main.thor",include_str "fixtures/reduce-notext/main.thor")]
def ext_floats : Files := [("main.thor",include_str "fixtures/reduce-floats/main.thor")]
def ext_words : Files := [("main.thor",include_str "fixtures/reduce-words/main.thor")]
def ext_types : Files := [("main.thor",include_str "fixtures/reduce-types/main.thor")]
def ext_constant : Files := [("main.thor",include_str "fixtures/reduce-constant/main.thor")]
def ext_guarded : Files := [("main.thor",include_str "fixtures/reduce-guarded/main.thor")]
def ext_protect : Files := [("main.thor",include_str "fixtures/reduce-protect/main.thor")]
def ext_math : Files := [("main.thor",include_str "fixtures/reduce-math/main.thor")]
def ext_shadow : Files := [("main.thor",include_str "fixtures/reduce-shadow/main.thor")]
def ext_fun : Files := [("main.thor",include_str "fixtures/reduce-fun/main.thor")]
def ext_fallback : Files := [("main.thor",include_str "fixtures/reduce-fallback/main.thor")]
def ext_nested : Files := [("main.thor",include_str "fixtures/reduce-nested/main.thor")]
def ext_limits : Files := [("main.thor",include_str "fixtures/reduce-limits/main.thor")]
def ext_late : Files := [("main.thor",include_str "fixtures/reduce-late/main.thor")]
def ext_limit2 : Files := [("main.thor",include_str "fixtures/reduce-limit2/main.thor")]
def ext_staged : Files := [("main.thor",include_str "fixtures/reduce-staged/main.thor")]
def ext_zero : Files := [("main.thor",include_str "fixtures/reduce-zero/main.thor")]
def ext_later : Files := [("main.thor",include_str "fixtures/reduce-later/main.thor")]
def ext_reductions : Files := [("main.thor",include_str "fixtures/reduce-reductions/main.thor")]

theorem reductionOrder :
    Obligations ext_ordered (printed ["9 true 1234"]) ∧
    Obligations ext_late (printed ["3 90 true"]) ∧
    Obligations ext_types (printed ["true 0"]) ∧
    Obligations ext_guarded (printed ["true 0"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem reductionPacks :
    Obligations ext_empty (printed ["0 false","-7 true","12"]) ∧
    Obligations ext_drop (printed ["3 true"]) ∧
    Obligations ext_exits (printed ["10","0 false","10","3 true"]) ∧
    Obligations ext_branch (printed ["7 2 2"]) ∧
    Obligations ext_later (printed ["3 true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem reductionPrecision :
    Obligations ext_zero (printed ["-0 0 -0 0"]) ∧
    Obligations ext_floats (printed ["true 1.5 -2"]) ∧
    Obligations ext_words (printed ["127 true 2 true"]) ∧
    Obligations ext_limits (printed ["true true -128 255"]) ∧
    Obligations ext_limit2 (printed ["true true"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem reductionSources :
    Obligations ext_text (printed ["apple rose true"]) ∧
    Obligations ext_notext (printed ["true false"]) ∧
    Obligations ext_protect (printed ["1 true"]) ∧
    Obligations ext_fun (printed ["-3"]) ∧
    Obligations ext_math (printed ["1 7"]) ∧
    Obligations ext_shadow (printed ["-3 3"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem reductionHost :
    Obligations ext_staged (printed ["7"]) ∧
    Obligations ext_reductions (printed ["-2 9"]) ∧
    Obligations ext_constant (printed ["5 -2 0"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem reductionArrays :
    Obligations ext_single (printed ["-4 2 4"]) ∧
    Obligations ext_nested (printed ["2 true"]) ∧
    Obligations ext_many (printed ["-8 7"]) ∧
    Obligations ext_fallback (printed ["1"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
